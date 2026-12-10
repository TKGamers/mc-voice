"use strict";
/**
 * MCBE Proximity Voice - เซิร์ฟเวอร์กลาง
 *  - /api/mc/sync  : แอดออนในเกมส่งตำแหน่ง/ค่าตั้งของผู้เล่นมาที่นี่ (ต้องมี x-api-key)
 *  - /ws           : เว็บแอปของผู้เล่นเชื่อมมาส่ง/รับเสียง
 *  เสียงถูกส่งต่อ (relay) เฉพาะคนที่อยู่ในระยะเท่านั้น
 */
const http = require("http");
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const { WebSocketServer } = require("ws");

/* ---------- ตัวบีบอัดเสียง IMA-ADPCM (เล็กลง 4 เท่าจาก PCM ดิบ ลดเน็ตที่ใช้ของคนฟัง) ---------- */
const ADPCM_STEP = [7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767];
const ADPCM_IDX = [-1,-1,-1,-1,2,4,6,8,-1,-1,-1,-1,2,4,6,8];
function adpcmEnc(pcm, st) {
  const n = pcm.length, out = new Uint8Array(4 + ((n + 1) >> 1));
  let pred = pcm[0], idx = st.idx | 0;
  out[0] = pred & 255; out[1] = (pred >> 8) & 255; out[2] = idx; out[3] = 0;
  for (let i = 0; i < n; i++) {
    let step = ADPCM_STEP[idx], diff = pcm[i] - pred, code = 0;
    if (diff < 0) { code = 8; diff = -diff; }
    let dq = step >> 3;
    if (diff >= step) { code |= 4; diff -= step; dq += step; }
    step >>= 1; if (diff >= step) { code |= 2; diff -= step; dq += step; }
    step >>= 1; if (diff >= step) { code |= 1; dq += step; }
    pred += code & 8 ? -dq : dq; if (pred > 32767) pred = 32767; else if (pred < -32768) pred = -32768;
    idx += ADPCM_IDX[code]; if (idx < 0) idx = 0; else if (idx > 88) idx = 88;
    if (i & 1) out[4 + (i >> 1)] |= code << 4; else out[4 + (i >> 1)] = code;
  }
  st.idx = idx; return out;
}
function adpcmDec(u8) {
  const n = (u8.length - 4) * 2, out = new Int16Array(n);
  let pred = (u8[0] | (u8[1] << 8)) << 16 >> 16, idx = Math.min(88, u8[2]);
  for (let i = 0; i < n; i++) {
    const code = i & 1 ? u8[4 + (i >> 1)] >> 4 : u8[4 + (i >> 1)] & 15;
    const step = ADPCM_STEP[idx]; let dq = step >> 3;
    if (code & 4) dq += step; if (code & 2) dq += step >> 1; if (code & 1) dq += step >> 2;
    pred += code & 8 ? -dq : dq; if (pred > 32767) pred = 32767; else if (pred < -32768) pred = -32768;
    idx += ADPCM_IDX[code]; if (idx < 0) idx = 0; else if (idx > 88) idx = 88;
    out[i] = pred;
  }
  return out;
}
// คิวส่งออกต่อคนฟัง: เกินนี้ (ไบต์) = เน็ตคนนั้นช้า ทิ้งเฉพาะเฟรมนี้ ไม่ให้ดีเลย์สะสมจนเงียบทั้งหมด
const SEND_QUEUE_MAX = Math.max(8000, Number(process.env.SEND_QUEUE_MAX) || 48000);

const PORT = process.env.PORT || 3000;
const API_KEY = process.env.API_KEY || "";
const SIM = process.env.SIM === "1"; // โหมดทดสอบโดยไม่ต้องเปิดเกม
// ระยะเสียงสูงสุด (บล็อก) ที่ผู้เล่นตั้งได้ แอดมินปรับได้ด้วยตัวแปร MAX_RANGE (ค่าเริ่มต้น 30)
// กำแพง: ทึบกี่บล็อกถึงไม่ได้ยินเลย (ค่าเริ่มต้น 2) / เสียงที่เล็ดลอดผ่านกำแพง 1 บล็อกเหลือกี่เท่า (ค่าเริ่มต้น 0.2)
const WALL_BLOCK_AT = Math.max(1, Math.round(Number(process.env.WALL_BLOCK_AT) || 2));
const WALL_THROUGH_VOL = Math.min(1, Math.max(0, Number(process.env.WALL_THROUGH_VOL) || 0.2));
const MAX_RANGE = Math.min(500, Math.max(5, Math.round(Number(process.env.MAX_RANGE) || 30)));
const SECRET = process.env.TOKEN_SECRET || crypto.createHash("sha256").update("vc:" + API_KEY).digest("hex");
// ไฟล์ทั้งหมดอยู่ในโฟลเดอร์เดียวกัน (อัปโหลดง่ายบนมือถือ) เสิร์ฟเฉพาะ 2 ไฟล์นี้เท่านั้น
const FILES = { "/": "index.html", "/index.html": "index.html", "/manifest.webmanifest": "manifest.webmanifest", "/icon-192.png": "icon-192.png", "/icon-512.png": "icon-512.png", "/config.json": "config.json" };

if (!API_KEY || API_KEY.length < 12) {
  console.error("!! ตั้งค่า API_KEY (ยาวอย่างน้อย 12 ตัวอักษร) ใน Environment ก่อนรัน");
  if (!SIM) process.exit(1);
}

/* ---------- state ---------- */
const mc = new Map(); // name -> {x,y,z,d,yaw,mic,deaf,range,seen,sim?,code?,codeExp?}
const clients = new Set(); // {ws,id,name,ready,hear,audience,lastVoice}

/* EG-BEGIN ---------- ตัวกันเสียงสะท้อน/เสียงรั่วเข้าไมค์ (ทำที่เซิร์ฟเวอร์ ใช้ได้กับทุกแอป/ทุกเครื่อง) ----------
 * หลักการ: เสียงที่ "ก๊อปปี้" มาจากอีกคน (ลำโพงของเครื่องหนึ่งดังเข้าไมค์ / คนนั่งห้องเดียวกันพูดเข้าไมค์กัน)
 * จะมีจังหวะดัง-เบาเหมือนต้นฉบับ แต่มาถึงเซิร์ฟเวอร์ "ช้ากว่าและ/หรือเบากว่า"
 * เซิร์ฟเวอร์เทียบจังหวะเสียงของแต่ละคนกับคนที่กำลังพูดและได้ยินกันอยู่ ถ้าเหมือนมาก = ตัวก๊อป -> ไม่ส่งต่อเฉพาะช่วงนั้น
 * ปิดได้ด้วย ECHO_GUARD=0 / ปรับความไวด้วย ECHO_CORR (ค่าเริ่มต้น 0.85 ยิ่งต่ำยิ่งตัดเสียงสะท้อนมาก แต่เสี่ยงตัดคนที่พูดซ้อนกันจริง) */
const EG_ON = process.env.ECHO_GUARD !== "0";
const EG_CORR = Math.min(0.99, Math.max(0.5, Number(process.env.ECHO_CORR) || 0.85));
// 1 ช่อง = 20ms (1 เฟรมเสียง) ใช้ "นาฬิกาเสมือน" ของแต่ละคนแทนเวลาที่เฟรมมาถึง เพื่อไม่ให้เน็ตสะดุดทำให้จังหวะเพี้ยน
const EG_N = 128, EG_W = 60, EG_MAXLAG = 30, EG_SLOT_MS = 20; // ดูย้อนหลัง 1.2 วินาที เทียบกับเสียงของคนอื่นที่ย้อนไปได้ 0.6 วินาที
let egDrops = 0;
function egNew() { return { env: new Float32Array(EG_N), stamp: new Float64Array(EG_N).fill(-1), score: 0, until: 0 }; }
function egSet(eg, slot, r) { const i = slot % EG_N; if (eg.stamp[i] !== slot) { eg.stamp[i] = slot; eg.env[i] = r; } else if (r > eg.env[i]) eg.env[i] = r; }
function egGet(eg, slot) { const i = ((slot % EG_N) + EG_N) % EG_N; return eg.stamp[i] === slot ? eg.env[i] : 0; }
function egSm(e, t) { return (egGet(e, t) + 2 * egGet(e, t - 1) + 3 * egGet(e, t - 2) + 2 * egGet(e, t - 3) + egGet(e, t - 4)) / 9; } // ทำให้เรียบ ทนเน็ตสะดุดเล็กน้อย
function egCorr(ex, ey, t, L) {
  // เทียบ "รายละเอียดจังหวะ" (การขึ้น-ลงของระดับเสียง) ไม่ใช่แค่ช่วงที่พูดพร้อมกัน จะได้ไม่ตัดคนที่พูดซ้อนกันจริงๆ
  let mx = 0, my = 0, sa = 0, sb = 0, saa = 0, sbb = 0, sab = 0;
  for (let k = 0; k < EG_W; k++) {
    const x0 = egSm(ex, t - k), x1 = egSm(ex, t - k - 3), y0 = egSm(ey, t - k - L), y1 = egSm(ey, t - k - L - 3);
    mx += x0; my += y0;
    const a = x0 - x1, b = y0 - y1;
    sa += a; sb += b; saa += a * a; sbb += b * b; sab += a * b;
  }
  const n = EG_W, va = saa - (sa * sa) / n, vb = sbb - (sb * sb) / n;
  mx /= n; my /= n;
  if (va <= 1e-8 || vb <= 1e-8 || mx < 0.002 || my < 0.002) return { c: 0, mx, my };
  return { c: (sab - (sa * sb) / n) / Math.sqrt(va * vb), mx, my };
}
/** บันทึกระดับเสียงของเฟรมนี้ลงไทม์ไลน์ของผู้ส่ง คืนค่าหมายเลขช่องเวลา */
function egPush(X, now, r) {
  const eg = X.eg;
  if (!eg.vt) eg.vt = now;
  else {
    const d = now - (eg.vt + EG_SLOT_MS);     // มาช้ากว่าจังหวะปกติเท่าไร
    if (d > 40) eg.vt = now;                  // ช่วงเงียบจริง (เว้นเกิน ~60ms): ยึดเวลาจริง
    else eg.vt += EG_SLOT_MS + Math.max(-40, d) * 0.1; // ต่อเนื่อง: เดินทีละ 20ms ปรับเข้าหาเวลาจริงช้าๆ ทนเน็ตกระตุก
  }
  eg.last = now;
  const slot = Math.floor(eg.vt / EG_SLOT_MS);
  egSet(eg, slot, r);
  return slot;
}
function pcmRms(buf) {
  const n = buf.length >> 1; let s = 0;
  for (let i = 0; i < n; i++) { const v = buf.readInt16LE(i * 2); s += v * v; }
  return n ? Math.sqrt(s / n) / 32768 : 0;
}
/** true = เฟรมนี้เป็นตัวก๊อป ไม่ควรส่งต่อ */
function egShouldDrop(X, slot, now) {
  const eg = X.eg;
  eg.n = (eg.n || 0) + 1;
  if (eg.n % 3 === 0) { // ตรวจทุก ~60ms พอ (ประหยัด CPU)
    let best = 0, bestL = -1, bx = 0, by = 0;
    for (const Y of clients) {
      if (Y === X || !Y.eg || !Y.ready || now - Y.lastVoice > 700 || !Y.audience.includes(X)) continue;
      for (let L = 0; L <= EG_MAXLAG; L++) {
        const r = egCorr(eg, Y.eg, slot, L);
        if (r.c > best) { best = r.c; bestL = L; bx = r.mx; by = r.my; }
      }
    }
    const hit = best >= EG_CORR && (bestL >= 3 || bx < by * 0.95); // ช้ากว่าต้นฉบับ (>=60ms) หรือเวลาใกล้เคียงกันแต่เบากว่า = ตัวก๊อป
    eg.score = hit ? Math.min(4, eg.score + 1) : Math.max(0, eg.score - 1);
    if (eg.score >= 2) eg.until = now + 300; else if (eg.score === 0) eg.until = 0;
  }
  return now < eg.until;
}
/* EG-END */

const byName = new Map();
const codes = new Map(); // code -> {name, exp}
const codeByName = new Map(); // name -> {code, exp} (ใช้รหัสเดิมซ้ำได้ถ้าเข้าเกมใหม่ภายในเวลา)
const recent = new Map(); // name -> เวลาที่แอดออนส่งข้อมูลผู้เล่นคนนี้ล่าสุด (กันกรณีซิงก์ขาดช่วงสั้นๆ)
const RECENT_MS = 120 * 1000;
let lastSync = 0; // เวลาที่เซิร์ฟเวอร์เกมส่งข้อมูลมาล่าสุด
const pendingApply = {}; // name -> {mic,deaf,range,gain,agc}
const calls = new Map(); // id -> {id,a,b,st:"ringing"|"active",t}
const callOf = new Map(); // name -> call
const notes = {}; // name -> [ข้อความสั้นๆ ให้แอดออนแจ้งผู้เล่น]
let callSeq = 0;
// เชื่อมแบบ "พิมพ์รหัสในเกม": เว็บสร้างรหัส -> ผู้เล่นพิมพ์รหัสในเมนูไมค์ในเกม -> เว็บรับโทเคน (ลดเวลาที่ต้องสลับออกจากเกม สำหรับ iOS)
const pairs = new Map(); // pairId -> {code, name, token, exp}
const pairByCode = new Map(); // code -> pairId
const pairTries = new Map(); // ชื่อผู้เล่น -> [เวลาที่ลอง]
const PAIR_MS = 15 * 60 * 1000;
// เชื่อมแบบ "ใส่ชื่อ Xbox บนเว็บ ก่อนเข้าเกม" (เหมาะกับ iOS): เว็บแจ้งชื่อ -> ผู้เล่นกดอนุญาตในเกมครั้งเดียว -> เว็บได้โทเคนเอง
const claims = new Map(); // claimId(ลับ) -> {pub, name, state, token, exp}
const claimPub = new Map(); // pub -> claimId
const claimBlock = new Map(); // ชื่อ -> เวลาที่ถูกบล็อก (หลังกดปฏิเสธ)
const CLAIM_MS = 20 * 60 * 1000;
const occMap = new Map(); // "ก|ข" -> {n,t} จำนวนบล็อกทึบที่กั้นระหว่างผู้เล่น (แอดออนตรวจให้)
const occKey = (a, b) => (a < b ? a + "|" + b : b + "|" + a);
let nextId = 1;

const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const num = (v, d = 0) => (Number.isFinite(+v) ? +v : d);

/* ---------- token ---------- */
const b64u = (s) => Buffer.from(s, "utf8").toString("base64url");
const sign = (p) => crypto.createHmac("sha256", SECRET).update(p).digest("base64url");
function makeToken(name) { const p = b64u(name); return p + "." + sign(p); }
function readToken(t) {
  if (typeof t !== "string") return null;
  const [p, s] = t.split(".");
  if (!p || !s) return null;
  const good = sign(p);
  if (s.length !== good.length || !crypto.timingSafeEqual(Buffer.from(s), Buffer.from(good))) return null;
  return Buffer.from(p, "base64url").toString("utf8");
}

/* ---------- link code ---------- */
function codeFor(name) {
  const now = Date.now();
  const cur = codeByName.get(name);
  if (cur && cur.exp > now && codes.has(cur.code)) return cur.code;
  if (cur) codes.delete(cur.code);
  let c;
  do { c = String(crypto.randomInt(100000, 1000000)); } while (codes.has(c));
  const exp = now + 30 * 60 * 1000;
  codes.set(c, { name, exp });
  codeByName.set(name, { code: c, exp });
  return c;
}
function dropCode(name) {
  const cur = codeByName.get(name);
  if (cur) { codes.delete(cur.code); codeByName.delete(name); }
}

/* ---------- rate limit ---------- */
const hits = new Map();
function limited(ip, max = 10, windowMs = 60000) {
  const now = Date.now();
  const h = (hits.get(ip) || []).filter((t) => now - t < windowMs);
  h.push(now);
  hits.set(ip, h);
  return h.length > max;
}
const ipOf = (req) => (req.headers["x-forwarded-for"] || "").split(",")[0].trim() || req.socket.remoteAddress;

/* ---------- เชื่อมด้วยชื่อ Xbox (ผู้เล่นอนุมัติในเกม) ---------- */
// ชื่อเทียบแบบไม่สนตัวพิมพ์ใหญ่เล็ก ช่องว่าง _ และท้าย #1234 ของ Xbox (ชื่อที่พิมพ์ที่เว็บอาจไม่ตรงกับ player.name ในเกมเป๊ะๆ)
const normName = (n) => String(n || "").normalize("NFKC").toLowerCase().replace(/#\d{1,6}$/, "").replace(/[\s_]+/g, "");
function onlineKey(key) { for (const n of mc.keys()) if (normName(n) === key) return n; return null; }
function cleanName(n) {
  n = String(n || "").replace(/[\u0000-\u001f]/g, "").trim();
  return n.length >= 1 && n.length <= 32 ? n : "";
}
function newClaim(name) {
  const now = Date.now();
  for (const [id, c] of claims) if (c.exp < now) { claimPub.delete(c.pub); claims.delete(id); }
  const key = normName(name);
  if (!key) return { error: "ใส่ชื่อ Xbox ให้ถูกต้อง" };
  if ((claimBlock.get(key) || 0) > now) return { error: "ชื่อนี้ปฏิเสธคำขอไว้ ลองใหม่ภายหลัง 10 นาที" };
  const mine = [...claims.values()].filter((c) => c.key === key && c.state === "pending");
  if (mine.length >= 3) return { error: "มีคำขอค้างอยู่แล้ว รอสักครู่หรือกดอนุญาตในเกม" };
  if (claims.size > 800) return { error: "ระบบไม่ว่าง ลองใหม่อีกครั้ง" };
  const id = crypto.randomBytes(18).toString("base64url");
  const pub = crypto.randomBytes(5).toString("hex");
  claims.set(id, { pub, name, key, state: "pending", token: null, exp: now + CLAIM_MS });
  claimPub.set(pub, id);
  return { id };
}
function claimDecision(name, pub, ok) {
  const id = claimPub.get(String(pub));
  const c = id && claims.get(id);
  if (!c || c.key !== normName(name) || c.state !== "pending") return;
  if (ok) { c.state = "approved"; c.real = name; c.token = makeToken(name); note(name, "อนุญาตแล้ว กลับไปที่หน้าเว็บ/แอปได้เลย"); }
  else { c.state = "denied"; claimBlock.set(c.key, Date.now() + 10 * 60 * 1000); note(name, "ปฏิเสธคำขอเชื่อมไมค์แล้ว"); }
}
function pendingClaimFor(name) {
  const now = Date.now();
  const key = normName(name);
  for (const c of claims.values()) if (c.key === key && c.state === "pending" && c.exp > now) return c.pub;
  return null;
}

/* ---------- เชื่อมแบบพิมพ์รหัสในเกม ---------- */
function newPair() {
  const now = Date.now();
  for (const [id, p] of pairs) if (p.exp < now) { pairByCode.delete(p.code); pairs.delete(id); }
  if (pairs.size > 500) return null;
  let code;
  do { code = String(crypto.randomInt(100000, 1000000)); } while (pairByCode.has(code));
  const id = crypto.randomBytes(18).toString("base64url");
  pairs.set(id, { code, name: null, token: null, exp: now + PAIR_MS });
  pairByCode.set(code, id);
  return { pairId: id, code };
}
function tryPair(name, code) {
  const now = Date.now();
  const t = (pairTries.get(name) || []).filter((x) => now - x < 60000);
  t.push(now); pairTries.set(name, t);
  if (t.length > 6) return note(name, "ลองรหัสบ่อยเกินไป รอ 1 นาทีแล้วลองใหม่");
  const id = pairByCode.get(String(code || "").trim());
  const p = id && pairs.get(id);
  if (!p || p.exp < now) return note(name, "รหัสไม่ถูกต้องหรือหมดอายุ ให้สร้างรหัสใหม่ที่หน้าเว็บ");
  p.name = name; p.token = makeToken(name);
  note(name, "เชื่อมไมค์สำเร็จ! กลับไปที่หน้าเว็บ/แอปเพื่อเริ่มใช้งาน");
}

/* ---------- โทรศัพท์ในเกม ---------- */
const RING_MS = 30000;
function note(n, msg) { (notes[n] = notes[n] || []).push(msg); }
function endCall(c, noteA, noteB) {
  calls.delete(c.id); callOf.delete(c.a); callOf.delete(c.b);
  if (noteA) note(c.a, noteA);
  if (noteB) note(c.b, noteB);
}
function callInfo(n) {
  const c = callOf.get(n);
  if (!c) return null;
  return { with: c.a === n ? c.b : c.a, st: c.st === "active" ? "active" : c.a === n ? "out" : "in" };
}
function handleEvent(ev) {
  const n = ev && ev.n;
  if (typeof n !== "string" || !mc.has(n)) return;
  if (ev.t === "pair") return tryPair(n, ev.code);
  if (ev.t === "claim") return claimDecision(n, ev.pub, ev.ok === true);
  const cur = callOf.get(n);
  if (ev.t === "call") {
    const to = String(ev.to || "");
    if (!to || to === n || !mc.has(to)) return note(n, "โทรไม่ได้ ไม่พบผู้เล่นปลายสายในเซิร์ฟเวอร์");
    if (cur) return note(n, "คุณกำลังอยู่ในสายอยู่แล้ว");
    if (callOf.has(to)) return note(n, to + " ไม่ว่าง (กำลังอยู่ในสาย)");
    const c = { id: ++callSeq, a: n, b: to, st: "ringing", t: Date.now() };
    calls.set(c.id, c); callOf.set(n, c); callOf.set(to, c);
  } else if (!cur) {
    return;
  } else if (ev.t === "answer") {
    if (cur.st === "ringing" && cur.b === n) { cur.st = "active"; cur.t = Date.now(); }
  } else if (ev.t === "decline") {
    if (cur.st === "ringing" && cur.b === n) endCall(cur, n + " ไม่รับสาย", null);
  } else if (ev.t === "hangup") {
    if (cur.st === "ringing") endCall(cur, cur.a === n ? null : n + " ไม่รับสาย", cur.a === n ? "สายที่โทรเข้าถูกยกเลิก" : null);
    else endCall(cur, cur.a === n ? null : "ปลายสายวางสายแล้ว", cur.a === n ? "ปลายสายวางสายแล้ว" : null);
  }
}
function tickCalls() {
  const now = Date.now();
  for (const c of [...calls.values()]) {
    if (!mc.has(c.a) || !mc.has(c.b)) endCall(c, "สายหลุด (ปลายสายออกจากเกม)", "สายหลุด (ปลายสายออกจากเกม)");
    else if (c.st === "ringing" && now - c.t > RING_MS) endCall(c, "ไม่มีคนรับสาย", "พลาดสายจาก " + c.a);
  }
}

/* ---------- proximity mix ---------- */
function recompute() {
  const list = [...clients].filter((c) => c.name && c.ready);
  for (const c of list) { c.hear = {}; c.audience = []; }
  for (const s of list) {
    const ps = mc.get(s.name);
    if (!ps || !ps.mic || ps.deaf) continue;
    for (const l of list) {
      if (l === s) continue;
      const pl = mc.get(l.name);
      if (!pl || pl.deaf || pl.d !== ps.d) continue;
      const dx = ps.x - pl.x, dy = ps.y - pl.y, dz = ps.z - pl.z;
      const dist = Math.hypot(dx, dy, dz);
      if (dist > ps.range) continue;
      const near = ps.range * 0.25;
      const baseVol = dist <= near ? 1 : 1 - (dist - near) / (ps.range - near);
      // กำแพงทึบกั้น: 1 บล็อก = ได้ยินเบาๆ และอู้ / ตั้งแต่ WALL_BLOCK_AT บล็อกขึ้นไป = ไม่ได้ยินเลย (เหมือนอยู่ไกลกัน)
      const wallN = (occMap.get(occKey(s.name, l.name)) || { n: 0 }).n;
      if (wallN >= WALL_BLOCK_AT) continue;
      const oc = wallN <= 0 ? 0 : 0.85;
      const vol = wallN <= 0 ? baseVol : baseVol * WALL_THROUGH_VOL;
      // pan: ซ้าย -1 .. ขวา +1 ตามทิศที่ผู้ฟังหันหน้า (yaw ของ MC: 0 = หัน +Z)
      const yaw = (pl.yaw * Math.PI) / 180;
      const hd = Math.hypot(dx, dz);
      let pan = 0;
      if (hd > 0.5) pan = clamp(((dx * -Math.cos(yaw) + dz * -Math.sin(yaw)) / hd) * 0.85, -1, 1);
      // ทิศทางจริงแบบ 3 มิติ: az = มุมจากด้านหน้าของผู้ฟัง (บวก = ขวา), el = มุมเงย/ก้ม
      const fx = -Math.sin(yaw), fz = Math.cos(yaw), rx = -Math.cos(yaw), rz = -Math.sin(yaw);
      const az = Math.atan2(dx * rx + dz * rz, dx * fx + dz * fz);
      const el = Math.atan2(dy, Math.max(hd, 0.001));
      l.hear[s.id] = [+vol.toFixed(2), +pan.toFixed(2), 0, +az.toFixed(2), +el.toFixed(2), +oc.toFixed(2)];
      s.audience.push(l);
    }
  }
  // สายโทรศัพท์ที่รับแล้ว: คู่สายได้ยินกันเต็มเสียงไม่จำกัดระยะ (คนข้างๆ ได้ยินแค่เสียงของเราตามระยะปกติ)
  for (const cl of calls.values()) {
    if (cl.st !== "active") continue;
    const A = byName.get(cl.a), B = byName.get(cl.b);
    for (const [s, l] of [[A, B], [B, A]]) {
      if (!s || !l || !s.ready || !l.ready) continue;
      const ps = mc.get(s.name), pl = mc.get(l.name);
      if (!ps || !pl || !ps.mic || ps.deaf || pl.deaf) continue;
      l.hear[s.id] = [1, 0, 1, 0, 0, 0];
      if (!s.audience.includes(l)) s.audience.push(l);
    }
  }
  for (const c of clients) {
    if (!c.name || c.ws.readyState !== 1) continue;
    const ps = mc.get(c.name);
    const names = {};
    for (const id of Object.keys(c.hear || {})) {
      const o = [...clients].find((x) => x.id === +id);
      if (o) names[id] = o.name;
    }
    c.ws.send(JSON.stringify({
      t: "mix",
      max: MAX_RANGE,
      v: c.hear || {},
      names,
      me: ps
        ? { online: true, mic: ps.mic, deaf: ps.deaf, range: ps.range, gain: ps.gain, agc: ps.agc, uw: !!ps.uw, call: callInfo(c.name), speaking: Date.now() - c.lastVoice < 500 }
        : { online: false },
    }));
  }
}

/* ---------- HTTP ---------- */
const MIME = { ".html": "text/html; charset=utf-8", ".webmanifest": "application/manifest+json", ".png": "image/png", ".json": "application/json; charset=utf-8" };
function body(req, max = 256 * 1024) {
  return new Promise((res, rej) => {
    let b = "";
    req.on("data", (d) => { b += d; if (b.length > max) { rej(new Error("big")); req.destroy(); } });
    req.on("end", () => { try { res(JSON.parse(b || "{}")); } catch (e) { rej(e); } });
  });
}
const send = (res, code, obj) => { res.writeHead(code, { "content-type": "application/json", "access-control-allow-origin": "*" }); res.end(JSON.stringify(obj)); };

const server = http.createServer(async (req, res) => {
  const url = req.url.split("?")[0];
  if (req.method === "OPTIONS") { res.writeHead(204, { "access-control-allow-origin": "*", "access-control-allow-methods": "GET,POST,OPTIONS", "access-control-allow-headers": "content-type", "access-control-max-age": "86400" }); return res.end(); }
  try {
    if (req.method === "POST" && url === "/api/mc/sync") {
      if (req.headers["x-api-key"] !== API_KEY) return send(res, 401, { ok: false });
      const data = await body(req);
      const now = Date.now();
      const seen = new Set();
      for (const p of data.players || []) {
        if (!p || typeof p.n !== "string") continue;
        seen.add(p.n);
        recent.set(p.n, now);
        lastSync = now;
        const old = mc.get(p.n) || {};
        mc.set(p.n, {
          ...old,
          x: num(p.x), y: num(p.y), z: num(p.z), d: String(p.d || "overworld"), yaw: num(p.yaw),
          mic: p.mic !== false, deaf: p.deaf === true, range: clamp(Math.round(num(p.range, 15)), 1, MAX_RANGE),
          gain: clamp(num(p.gain, 1), 0.25, 4), agc: p.agc !== false, uw: p.uw === true, seen: now,
        });
      }
      for (const [n, ps] of mc) if (!ps.sim && !seen.has(n)) mc.delete(n);
      for (const ev of Array.isArray(data.events) ? data.events.slice(0, 50) : []) handleEvent(ev);
      tickCalls();
      for (const o of Array.isArray(data.occ) ? data.occ.slice(0, 400) : []) if (Array.isArray(o) && o.length === 3) occMap.set(occKey(String(o[0]), String(o[1])), { n: clamp(Math.round(num(o[2])), 0, 8), t: now });
      for (const [k, v] of occMap) if (now - v.t > 4000) occMap.delete(k);
      const out = {};
      for (const n of seen) {
        const ps = mc.get(n);
        const c = byName.get(n);
        const connected = !!(c && c.ready);
        out[n] = { c: connected ? 1 : 0, s: connected && Date.now() - c.lastVoice < 500 ? 1 : 0 };
        if (!connected) out[n].code = codeFor(n);
        const ci = callInfo(n);
        if (ci) out[n].call = ci;
        const cp = pendingClaimFor(n);
        if (cp) out[n].claim = cp;
        if (notes[n] && notes[n].length) { out[n].note = notes[n].splice(0, 5); }
      }
      const apply = JSON.parse(JSON.stringify(pendingApply));
      for (const k of Object.keys(pendingApply)) delete pendingApply[k];
      recompute();
      return send(res, 200, { ok: true, p: out, apply, max: MAX_RANGE });
    }
    if (req.method === "POST" && url === "/api/link") {
      if (limited(ipOf(req), 120)) return send(res, 429, { ok: false, error: "ลองบ่อยเกินไป รอสักครู่" });
      const data = await body(req);
      if (SIM && typeof data.sim === "string" && data.sim.trim()) {
        const name = data.sim.trim().slice(0, 32);
        return send(res, 200, { ok: true, name, token: makeToken(name) });
      }
      const code = String(data.code || "").replace(/\D/g, "");
      const ent = codes.get(code);
      if (!ent || ent.exp < Date.now()) {
        if (Date.now() - lastSync > 20000) return send(res, 404, { ok: false, error: "เซิร์ฟเวอร์เสียงตัวนี้ไม่ได้รับข้อมูลจากเกมเลย คุณอาจเปิดเว็บผิดลิงก์ ให้เปิดลิงก์ที่ขึ้นข้างรหัสในเกมแทน (เช่น mc-voice-1.onrender.com)" });
        return send(res, 404, { ok: false, error: "ไม่พบรหัสนี้ หรือรหัสหมดอายุ ให้ดูรหัสใหม่จากข้อความในเกม (บนจอ/แถบด้านล่าง) แล้วลองอีกครั้ง" });
      }
      const name = ent.name;
      if (!mc.has(name) && Date.now() - (recent.get(name) || 0) > RECENT_MS) return send(res, 404, { ok: false, error: "รหัสถูกต้อง แต่ตอนนี้ไม่พบคุณในเกม (ต้องอยู่ในเซิร์ฟเวอร์ระหว่างกรอกรหัส) เข้าเกมแล้วลองใหม่" });
      dropCode(name);
      return send(res, 200, { ok: true, name, token: makeToken(name) });
    }
    if (req.method === "POST" && url === "/api/pair/new") {
      if (limited("pair:" + ipOf(req), 120)) return send(res, 429, { ok: false, error: "ลองบ่อยเกินไป รอสักครู่" });
      const np = newPair();
      return np ? send(res, 200, { ok: true, ...np }) : send(res, 503, { ok: false, error: "ระบบไม่ว่าง ลองใหม่อีกครั้ง" });
    }
    if (req.method === "POST" && url === "/api/claim/new") {
      if (limited("claimip:" + ipOf(req), 300)) return send(res, 429, { ok: false, error: "ลองบ่อยเกินไป รอสักครู่" });
      const data = await body(req);
      const name = cleanName(data.name);
      if (name && limited("claimname:" + normName(name), 8)) return send(res, 429, { ok: false, error: "ขอเชื่อมบ่อยเกินไป รอสักครู่แล้วลองใหม่" });
      if (!name) return send(res, 400, { ok: false, error: "ใส่ชื่อ Xbox (ชื่อในเกม) ให้ถูกต้อง" });
      const r = newClaim(name);
      return r.error ? send(res, 429, { ok: false, error: r.error }) : send(res, 200, { ok: true, id: r.id });
    }
    if (req.method === "GET" && url === "/api/claim/status") {
      const id = new URL(req.url, "http://x").searchParams.get("id") || "";
      const c = claims.get(id);
      if (!c || c.exp < Date.now()) return send(res, 200, { ok: true, state: "expired" });
      if (c.state === "approved") { claims.delete(id); claimPub.delete(c.pub); return send(res, 200, { ok: true, state: "approved", token: c.token, name: c.real || c.name }); }
      return send(res, 200, { ok: true, state: c.state, online: !!onlineKey(c.key) });
    }
    if (req.method === "GET" && url === "/api/pair/status") {
      const id = new URL(req.url, "http://x").searchParams.get("id") || "";
      const p = pairs.get(id);
      if (!p || p.exp < Date.now()) return send(res, 200, { ok: true, linked: false, expired: true });
      if (!p.token) return send(res, 200, { ok: true, linked: false });
      pairs.delete(id); pairByCode.delete(p.code);
      return send(res, 200, { ok: true, linked: true, token: p.token, name: p.name });
    }
    // หน้าตรวจปัญหาสำหรับแอดมิน: เปิด /api/stats?key=API_KEY ดูว่าใครส่ง/รับเสียงได้กี่แพ็กเก็ต และใครโดนทิ้งเพราะเน็ตช้า
    if (req.method === "GET" && url === "/api/stats") {
      const key = new URL(req.url, "http://x").searchParams.get("key") || req.headers["x-api-key"];
      if (!API_KEY || key !== API_KEY) return send(res, 401, { ok: false });
      const now = Date.now();
      return send(res, 200, { ok: true, lastSyncAgoMs: now - lastSync, inGame: [...mc.keys()], clients: [...clients].map((x) => ({
        name: x.name, ready: x.ready, codec: x.codec, online: !!(x.name && mc.has(x.name)), mic: (mc.get(x.name) || {}).mic, deaf: (mc.get(x.name) || {}).deaf, range: (mc.get(x.name) || {}).range,
        sentPackets: x.inN, receivedPackets: x.outN, droppedSlowNet: x.dropN, echoGuardDropped: x.egN, queueBytes: x.ws.bufferedAmount,
        hears: Object.keys(x.hear || {}).length, audience: x.audience.map((a) => a.name), connectedSec: Math.round((now - x.at) / 1000), device: x.ua,
      })) });
    }
    if (url === "/api/info") return send(res, 200, { ok: true, sim: SIM, players: mc.size, max: MAX_RANGE });
    if (req.method === "GET" && FILES[url]) {
      const full = path.join(__dirname, FILES[url]);
      if (fs.existsSync(full)) {
        res.writeHead(200, { "content-type": MIME[path.extname(full)] || "application/octet-stream", "cache-control": "no-cache", "access-control-allow-origin": "*" });
        return fs.createReadStream(full).pipe(res);
      }
    }
    res.writeHead(404); res.end("not found");
  } catch (e) {
    send(res, 400, { ok: false });
  }
});

/* ---------- WebSocket ---------- */
const wss = new WebSocketServer({ server, path: "/ws", maxPayload: 16 * 1024 });
wss.on("connection", (ws, req) => {
  const c = { ws, id: 0, name: null, ready: false, hear: {}, audience: [], lastVoice: 0, alive: true, codec: "pcm", inN: 0, outN: 0, dropN: 0, egN: 0, at: Date.now(), ua: String(req.headers["user-agent"] || "").slice(0, 120) };
  const kill = setTimeout(() => { if (!c.name) ws.close(4000, "auth timeout"); }, 8000);
  ws.on("pong", () => (c.alive = true));
  ws.on("message", (data, isBinary) => {
    if (isBinary) {
      if (!c.ready || data.length < 8 || data.length > 4096) return;
      const ps = mc.get(c.name);
      if (!ps || !ps.mic || ps.deaf) return;
      // แปลงเป็น PCM เพื่อวัดระดับเสียง (ตัวกันเสียงสะท้อน) / ส่งต่อให้แอปรุ่นเก่าที่รับ PCM
      let pcm = null;
      if (c.codec === "adpcm") { if ((data.length - 4) % 2) return; const d = adpcmDec(data); pcm = Buffer.from(d.buffer, d.byteOffset, d.byteLength); }
      else { if (data.length < 64) return; pcm = data; }
      c.inN++;
      c.lastVoice = Date.now();
      if (EG_ON) {
        if (!c.eg) c.eg = egNew();
        const slot = egPush(c, c.lastVoice, pcmRms(pcm));
        if (egShouldDrop(c, slot, c.lastVoice)) { egDrops++; c.egN++; return; }
      }
      let outPcm = null, outAd = null;
      const mk = (b) => { const o = Buffer.allocUnsafe(2 + b.length); o.writeUInt16BE(c.id, 0); Buffer.from(b.buffer, b.byteOffset, b.byteLength).copy(o, 2); return o; };
      for (const l of c.audience) {
        if (l.ws.readyState !== 1) continue;
        if (l.ws.bufferedAmount > SEND_QUEUE_MAX) { l.dropN++; continue; } // เน็ตคนฟังช้า: ทิ้งเฟรมนี้ ไม่ให้ค้างจนไม่ได้ยินใครเลย
        let o;
        if (l.codec === "adpcm") {
          if (!outAd) {
            if (c.codec === "adpcm") outAd = mk(data);
            else { if (!c.txSt) c.txSt = { idx: 0 }; outAd = mk(adpcmEnc(new Int16Array(pcm.buffer.slice(pcm.byteOffset, pcm.byteOffset + (pcm.length & ~1))), c.txSt)); }
          }
          o = outAd;
        } else o = outPcm || (outPcm = mk(pcm));
        l.ws.send(o, { binary: true }); l.outN++;
      }
      return;
    }
    let m;
    try { m = JSON.parse(data.toString()); } catch { return; }
    if (m.t === "auth") {
      if (limited("ws:" + ipOf(req), 1500)) return ws.close(4003, "rate"); // กันถล่มเท่านั้น (หลายคนใช้ IP เดียวกันได้)
      const name = readToken(m.token);
      if (!name) return ws.close(4002, "bad token");
      if (limited("wsn:" + name, 40)) return ws.close(4003, "rate"); // จำกัดตามผู้เล่นแต่ละคน
      const old = byName.get(name);
      if (old && old !== c) old.ws.close(4001, "replaced");
      c.name = name; c.id = nextId++; if (nextId > 65000) nextId = 1;
      c.codec = m.codec === "adpcm" ? "adpcm" : "pcm"; // แอปเก่าที่ไม่บอก codec = PCM เหมือนเดิม
      byName.set(name, c); clients.add(c); clearTimeout(kill);
      ws.send(JSON.stringify({ t: "hello", name, sim: SIM, max: MAX_RANGE, codec: c.codec }));
    } else if (!c.name) {
      return;
    } else if (m.t === "ready") {
      c.ready = true;
    } else if (m.t === "set") {
      const set = {};
      if (typeof m.mic === "boolean") set.mic = m.mic;
      if (typeof m.deaf === "boolean") set.deaf = m.deaf;
      if (m.range !== undefined) set.range = clamp(Math.round(num(m.range, 15)), 1, MAX_RANGE);
      if (m.gain !== undefined) set.gain = clamp(num(m.gain, 1), 0.25, 4);
      if (typeof m.agc === "boolean") set.agc = m.agc;
      const ps = mc.get(c.name);
      if (SIM) {
        if (!ps) mc.set(c.name, { x: 0, y: 64, z: 0, d: "overworld", yaw: 0, mic: true, deaf: false, range: 15, gain: 1, agc: true, sim: true, ...set });
        else Object.assign(ps, set);
      } else {
        pendingApply[c.name] = { ...(pendingApply[c.name] || {}), ...set };
        if (ps) Object.assign(ps, set);
      }
    } else if (m.t === "callact") {
      if (m.act === "hangup") handleEvent({ n: c.name, t: "hangup" });
      else if (SIM && m.act === "call") handleEvent({ n: c.name, t: "call", to: m.to });
      else if (SIM && (m.act === "answer" || m.act === "decline")) handleEvent({ n: c.name, t: m.act });
    } else if (m.t === "pos" && SIM) {
      const ps = mc.get(c.name) || { d: "overworld", mic: true, deaf: false, range: 15, gain: 1, agc: true };
      mc.set(c.name, { ...ps, sim: true, x: num(m.x), y: 64, z: num(m.z), yaw: num(m.yaw), seen: Date.now() });
    }
  });
  ws.on("close", () => {
    clearTimeout(kill);
    clients.delete(c);
    if (c.name && byName.get(c.name) === c) byName.delete(c.name);
  });
});
setInterval(() => {
  for (const c of clients) {
    if (!c.alive) { c.ws.terminate(); continue; }
    c.alive = false; c.ws.ping();
  }
  tickCalls();
  const t = Date.now();
  for (const [c, e] of codes) if (e.exp < t) { codes.delete(c); if ((codeByName.get(e.name) || {}).code === c) codeByName.delete(e.name); }
  for (const [n, at] of recent) if (t - at > 10 * 60 * 1000) recent.delete(n);
  for (const [k, at] of claimBlock) if (at < t) claimBlock.delete(k);
  if (egDrops) { console.log("[echo-guard] ตัดเฟรมเสียงสะท้อน/เสียงรั่ว " + egDrops + " เฟรมใน 20 วินาทีที่ผ่านมา"); egDrops = 0; }
  for (const [k, h] of hits) if (!h.length || t - h[h.length - 1] > 120000) hits.delete(k);
  if (SIM) recompute();
}, 20000);
if (SIM) setInterval(() => { tickCalls(); recompute(); }, 250);

server.listen(PORT, () => console.log(`Voice server พร้อมที่พอร์ต ${PORT} | ระยะเสียงสูงสุด ${MAX_RANGE} บล็อก${SIM ? " (โหมดทดสอบ SIM)" : ""}`));
