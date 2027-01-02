import StarkGen.FiatShamir.Grammar

/-! SHA-256 on byte lists for the differential test. -/
namespace StarkGen.FiatShamir.Discharge.Executable
open V2.Sound.RO

private def roundK : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rot (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))

private def block (s : Array UInt32) (msg : Array UInt8) (off : ℕ) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [:16] do
    let j := off + 4*i
    w := w.push ((msg[j]!.toUInt32 <<< 24) ||| (msg[j+1]!.toUInt32 <<< 16) |||
      (msg[j+2]!.toUInt32 <<< 8) ||| msg[j+3]!.toUInt32)
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let u := rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)
    let v := rot y 17 ^^^ rot y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + u + w[i-7]! + v)
  let mut t := s
  for i in [:64] do
    let (a,b,c,d) := (t[0]!,t[1]!,t[2]!,t[3]!)
    let (e,f,g,h) := (t[4]!,t[5]!,t[6]!,t[7]!)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let maj := (a &&& b) ^^^ (b &&& c) ^^^ (c &&& a)
    let u := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) + ch + roundK[i]! + w[i]!
    let v := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + maj
    t := #[u+v,a,b,c,d+u,e,f,g]
  return Array.zipWith (· + ·) s t

def sha256 (x : Bytes) : Bytes :=
  let n := x.length
  let msg := (x ++ [(128 : UInt8)] ++ List.replicate ((119-n%64)%64) (0 : UInt8) ++
    ((List.range 8).reverse.map fun j => ((8*n) >>> (8*j)).toUInt8)).toArray
  let initial : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                   0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  let out := (List.range (msg.size/64)).foldl (fun s i => block s msg (64*i)) initial
  out.toList.flatMap fun a => (le32 a.toNat).reverse

#guard sha256 [97,98,99] == [186,120,22,191,143,1,207,234,65,65,64,222,93,174,34,35,
    176,3,97,163,150,23,122,156,180,16,255,97,242,0,21,173]

#guard sha256 (List.replicate 80 97) == [15,69,232,88,251,196,23,108,223,78,65,31,136,40,30,222,
    252,57,10,229,175,231,223,15,68,205,146,151,240,166,69,128]

end StarkGen.FiatShamir.Discharge.Executable
