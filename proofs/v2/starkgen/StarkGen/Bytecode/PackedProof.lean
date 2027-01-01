import StarkGen.Bytecode.HandArithmetic

noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

/-- Value of each temporary in the straight-line block. -/
def wire (r : ℕ) : E :=
  if r < 167 then (start e).regs r else
  if r < 303 then
    if r < 235 then
      if r < 201 then
        if r < 184 then
          if r < 175 then
            if r < 171 then
              if r < 169 then
                if r < 168 then
                  nodes e
                else common e
              else if r < 170 then
                  transfer e
                else fixedBlocks e
            else if r < 173 then
                if r < 172 then
                  withdraw e
                else recipientSalt e
              else if r < 174 then
                  chunkTransfer e
                else initial e
          else if r < 179 then
              if r < 177 then
                if r < 176 then
                  full e
                else owner e
              else if r < 178 then
                  node e
                else inLeaf e
            else if r < 181 then
                if r < 180 then
                  outLeaf e
                else pairLeaf e
              else if r < 182 then
                  occupied e
                else if r < 183 then
                    extra e
                  else rightInit e
        else if r < 192 then
            if r < 188 then
              if r < 186 then
                if r < 185 then
                  fullNode e
                else noteFirst e
              else if r < 187 then
                  domain e
                else lengthWord e
            else if r < 190 then
                if r < 189 then
                  domainAt e
                else lengthAt e
              else if r < 191 then
                  leafFlag e
                else tweak e
          else if r < 196 then
              if r < 194 then
                if r < 193 then
                  schedule0 e
                else schedule1 e
              else if r < 195 then
                  initialLeft e
                else schedule2 e
            else if r < 198 then
                if r < 197 then
                  initialRight e
                else header e
              else if r < 199 then
                  schedule3 e
                else if r < 200 then
                    schedule4 e
                  else initialLast e
      else if r < 218 then
          if r < 209 then
            if r < 205 then
              if r < 203 then
                if r < 202 then
                  flags e
                else schedule5 e
              else if r < 204 then
                  chunk8 e
                else chunk10 e
            else if r < 207 then
                if r < 206 then
                  chunk14 e
                else blocks0 e
              else if r < 208 then
                  blocks6 e
                else blocks8 e
          else if r < 213 then
              if r < 211 then
                if r < 210 then
                  blocks10 e
                else blocks14 e
              else if r < 212 then
                  absorb0 e
                else absorb6 e
            else if r < 215 then
                if r < 214 then
                  absorb8 e
                else absorb10 e
              else if r < 216 then
                  absorb14 e
                else if r < 217 then
                    saltDomain e
                  else salt e
        else if r < 226 then
            if r < 222 then
              if r < 220 then
                if r < 219 then
                  absorbStart e
                else schedule6 e
              else if r < 221 then
                  absorbPair6 e
                else schedule7 e
            else if r < 224 then
                if r < 223 then
                  absorbPair10 e
                else schedule8 e
              else if r < 225 then
                  absorbPair14 e
                else schedule9 e
          else if r < 230 then
              if r < 228 then
                if r < 227 then
                  schedule10 e
                else schedule11 e
              else if r < 229 then
                  pathBlocks e
                else pathRows e
            else if r < 232 then
                if r < 231 then
                  path e
                else right e
              else if r < 233 then
                  left e
                else if r < 234 then
                    rightBit e
                  else direction e
    else if r < 269 then
        if r < 252 then
          if r < 243 then
            if r < 239 then
              if r < 237 then
                if r < 236 then
                  pathStart e
                else delta0 e
              else if r < 238 then
                  delta1 e
                else delta2 e
            else if r < 241 then
                if r < 240 then
                  delta3 e
                else delta4 e
              else if r < 242 then
                  delta5 e
                else delta6 e
          else if r < 247 then
              if r < 245 then
                if r < 244 then
                  delta7 e
                else delta8 e
              else if r < 246 then
                  delta9 e
                else delta10 e
            else if r < 249 then
                if r < 248 then
                  delta11 e
                else delta12 e
              else if r < 250 then
                  delta13 e
                else if r < 251 then
                    delta14 e
                  else delta15 e
        else if r < 260 then
            if r < 256 then
              if r < 254 then
                if r < 253 then
                  delta16 e
                else delta17 e
              else if r < 255 then
                  delta18 e
                else delta19 e
            else if r < 258 then
                if r < 257 then
                  path6 e
                else path7 e
              else if r < 259 then
                  pathLeft e
                else path8 e
          else if r < 264 then
              if r < 262 then
                if r < 261 then
                  path9 e
                else path10 e
              else if r < 263 then
                  lastDelta e
                else path11 e
            else if r < 266 then
                if r < 265 then
                  rangeRows e
                else rangeSelector e
              else if r < 267 then
                  boolean0 e
                else if r < 268 then
                    boolean10 e
                  else boolean20 e
      else if r < 286 then
          if r < 277 then
            if r < 273 then
              if r < 271 then
                if r < 270 then
                  boolean1 e
                else boolean11 e
              else if r < 272 then
                  boolean21 e
                else boolean2 e
            else if r < 275 then
                if r < 274 then
                  boolean12 e
                else boolean22 e
              else if r < 276 then
                  boolean3 e
                else boolean13 e
          else if r < 281 then
              if r < 279 then
                if r < 278 then
                  boolean23 e
                else boolean4 e
              else if r < 280 then
                  boolean14 e
                else boolean24 e
            else if r < 283 then
                if r < 282 then
                  boolean5 e
                else boolean15 e
              else if r < 284 then
                  boolean25 e
                else if r < 285 then
                    boolean6 e
                  else boolean16 e
        else if r < 294 then
            if r < 290 then
              if r < 288 then
                if r < 287 then
                  boolean26 e
                else boolean7 e
              else if r < 289 then
                  boolean17 e
                else boolean27 e
            else if r < 292 then
                if r < 291 then
                  boolean8 e
                else boolean18 e
              else if r < 293 then
                  boolean28 e
                else boolean9 e
          else if r < 298 then
              if r < 296 then
                if r < 295 then
                  boolean19 e
                else boolean29 e
              else if r < 297 then
                  valueWord e
                else valueCheck e
            else if r < 300 then
                if r < 299 then
                  range0 e
                else range1 e
              else if r < 301 then
                  range2 e
                else if r < 302 then
                    range3 e
                  else range4 e
  else if r < 371 then
      if r < 337 then
        if r < 320 then
          if r < 311 then
            if r < 307 then
              if r < 305 then
                if r < 304 then
                  range5 e
                else range6 e
              else if r < 306 then
                  range7 e
                else range8 e
            else if r < 309 then
                if r < 308 then
                  conserve e
                else partialBit0 e
              else if r < 310 then
                  partialBit1 e
                else partialBit2 e
          else if r < 315 then
              if r < 313 then
                if r < 312 then
                  partialBit3 e
                else partialBit4 e
              else if r < 314 then
                  partialBit5 e
                else partialBit6 e
            else if r < 317 then
                if r < 316 then
                  partialBit7 e
                else partialBit8 e
              else if r < 318 then
                  partialBit9 e
                else if r < 319 then
                    partialBit10 e
                  else partialBit11 e
        else if r < 328 then
            if r < 324 then
              if r < 322 then
                if r < 321 then
                  partialBit12 e
                else partialBit13 e
              else if r < 323 then
                  partialBit14 e
                else partialWord e
            else if r < 326 then
                if r < 325 then
                  partialCheck e
                else value0 e
              else if r < 327 then
                  value1 e
                else value2 e
          else if r < 332 then
              if r < 330 then
                if r < 329 then
                  value3 e
                else value4 e
              else if r < 331 then
                  value5 e
                else value6 e
            else if r < 334 then
                if r < 333 then
                  value7 e
                else spent e
              else if r < 335 then
                  excess e
                else if r < 336 then
                    balance e
                  else fee e
      else if r < 354 then
          if r < 345 then
            if r < 341 then
              if r < 339 then
                if r < 338 then
                  feeDelta e
                else feeDiff e
              else if r < 340 then
                  feeCheck e
                else equations e
            else if r < 343 then
                if r < 342 then
                  value8 e
                else inputRow e
              else if r < 344 then
                  occupancy e
                else empty e
          else if r < 349 then
              if r < 347 then
                if r < 346 then
                  vacant e
                else occupancy0 e
              else if r < 348 then
                  carry e
                else publicDigest e 0
            else if r < 351 then
                if r < 350 then
                  publicDigest e 1
                else publicDigest e 2
              else if r < 352 then
                  publicDigest e 3
                else if r < 353 then
                    publicDigest e 4
                  else publicDigest e 5
        else if r < 362 then
            if r < 358 then
              if r < 356 then
                if r < 355 then
                  publicDigest e 6
                else publicDigest e 7
              else if r < 357 then
                  publicDigest e 8
                else publicDigest e 9
            else if r < 360 then
                if r < 359 then
                  publicDigest e 10
                else emptyDigest e 0
              else if r < 361 then
                  emptyDigest e 1
                else emptyDigest e 2
          else if r < 366 then
              if r < 364 then
                if r < 363 then
                  emptyDigest e 3
                else emptyDigest e 4
              else if r < 365 then
                  emptyDigest e 5
                else emptyDigest e 6
            else if r < 368 then
                if r < 367 then
                  emptyDigest e 7
                else emptyDigest e 8
              else if r < 369 then
                  emptyDigest e 9
                else if r < 370 then
                    emptyDigest e 10
                  else frontierDigest e 0
    else if r < 405 then
        if r < 388 then
          if r < 379 then
            if r < 375 then
              if r < 373 then
                if r < 372 then
                  frontierDigest e 1
                else frontierDigest e 2
              else if r < 374 then
                  frontierDigest e 3
                else frontierDigest e 4
            else if r < 377 then
                if r < 376 then
                  frontierDigest e 5
                else frontierDigest e 6
              else if r < 378 then
                  frontierDigest e 7
                else frontierDigest e 8
          else if r < 383 then
              if r < 381 then
                if r < 380 then
                  frontierDigest e 9
                else frontierDigest e 10
              else if r < 382 then
                  statePack0 e
                else statePack1 e
            else if r < 385 then
                if r < 384 then
                  statePack2 e
                else partnerPack0 e
              else if r < 386 then
                  partnerPack1 e
                else if r < 387 then
                    partnerPack2 e
                  else publicPack0 e
        else if r < 396 then
            if r < 392 then
              if r < 390 then
                if r < 389 then
                  publicPack1 e
                else publicPack2 e
              else if r < 391 then
                  publicScaled0 e
                else publicDiff0 e
            else if r < 394 then
                if r < 393 then
                  publicCheck0 e
                else publicScaled1 e
              else if r < 395 then
                  publicDiff1 e
                else publicCheck1 e
          else if r < 400 then
              if r < 398 then
                if r < 397 then
                  publicScaled2 e
                else publicDiff2 e
              else if r < 399 then
                  publicCheck2 e
                else emptyPack0 e
            else if r < 402 then
                if r < 401 then
                  emptyPack1 e
                else emptyPack2 e
              else if r < 403 then
                  emptyScaled0 e
                else if r < 404 then
                    emptyDiff0 e
                  else emptyCheck0 e
      else if r < 422 then
          if r < 413 then
            if r < 409 then
              if r < 407 then
                if r < 406 then
                  emptyScaled1 e
                else emptyDiff1 e
              else if r < 408 then
                  emptyCheck1 e
                else emptyScaled2 e
            else if r < 411 then
                if r < 410 then
                  emptyDiff2 e
                else emptyCheck2 e
              else if r < 412 then
                  frontierPack0 e
                else frontierPack1 e
          else if r < 417 then
              if r < 415 then
                if r < 414 then
                  frontierPack2 e
                else frontierScaled0 e
              else if r < 416 then
                  frontierDiff0 e
                else frontierCheck0 e
            else if r < 419 then
                if r < 418 then
                  frontierScaled1 e
                else frontierDiff1 e
              else if r < 420 then
                  frontierCheck1 e
                else if r < 421 then
                    frontierScaled2 e
                  else frontierDiff2 e
        else if r < 430 then
            if r < 426 then
              if r < 424 then
                if r < 423 then
                  frontierCheck2 e
                else publicAsset e
              else if r < 425 then
                  assetDelta e
                else inputAssetRow e
            else if r < 428 then
                if r < 427 then
                  inputAsset e
                else changeAssetRow e
              else if r < 429 then
                  changeAsset e
                else recipientAssetRow e
          else if r < 434 then
              if r < 432 then
                if r < 431 then
                  recipientAsset e
                else publicAmount e
              else if r < 433 then
                  amountDelta e
                else amountRow e
            else if r < 436 then
                if r < 435 then
                  withdrawAmount e
                else variantCheck e
              else if r < 437 then
                  scalarLast e
                else if r < 438 then
                    scalars e
                  else digestLast e

def Agree (s : State E) (n : ℕ) := ∀ r, r < n → s.regs r = wire e r

def Segment (a b : ℕ) (xs : List Instr) :=
  ∀ s, Agree e s a → Agree e (xs.foldl (step payment_description e) s) b

variable {e}

theorem join {a b c : ℕ} {xs ys}
    (h : Segment e a b xs) (g : Segment e b c ys) : Segment e a c (xs ++ ys) := by
  intro s hs
  rw [List.foldl_append]
  exact g _ (h _ hs)

theorem single {a b c : ℕ} {i xs}
    (h : ∀ s, Agree e s a → Agree e (step payment_description e s i) b)
    (g : Segment e b c xs) : Segment e a c (i :: xs) :=
  fun s hs => g _ (h s hs)

theorem grow {s : State E} {a : ℕ} {v : E} (h : Agree e s a) (hv : v = wire e a) :
    Agree e (s.set a v) (a+1) := by
  intro r hr
  by_cases he : r = a
  · subst r; exact (Function.update_self _ _ _).trans hv
  · exact (Function.update_of_ne he _ _).trans (h _ (by omega))

theorem growBlock {s : State E} {a : ℕ} {f : ℕ → E} (h : Agree e s a)
    (hv : ∀ k, k < 11 → f k = wire e (a+k)) :
    Agree e (s.setBlock a 11 f) (a+11) := by
  intro r hr
  by_cases he : r < a
  · simp only [State.setBlock,ite_eq_right (show ¬ (a ≤ r ∧ r < a+11) by omega)]
    exact h _ he
  · simp only [State.setBlock,ite_eq_left (show a ≤ r ∧ r < a+11 by omega)]
    exact (hv (r-a) (by omega)).trans (congrArg _ (by omega))

theorem dot_eq (s : State E) (a : ℕ) (ts : List DotTerm)
    (h : Agree e s a) (ht : ts.all (fun t => decide (t.src < a)) = true)
    (he : ∀ j, j < 11 →
      digest e (ts.map fun t => (wire e t.src,t.br,t.gate)) j = wire e (a+j)) :
    Agree e (step payment_description e s (.dots a 10 true ts)) (a+11) := by
  simp only [step]
  apply growBlock h
  intro j hj
  rw [← he j hj]
  let lift := fun t : DotTerm => (wire e t.src,t.br,t.gate)
  have eq : ((ts.map lift).filter fun t => gateOpen e t.2.2) =
      (ts.filter fun t => gateOpen e t.gate).map lift := by
    rw [List.filter_map]
    rfl
  unfold digest
  rw [eq]
  simp only [List.map_map]
  have val (t : DotTerm) (hm : t ∈ ts.filter (fun t => gateOpen e t.gate)) :
      s.regs t.src = wire e t.src :=
    h _ (of_decide_eq_true (List.all_eq_true.mp ht _ (List.mem_filter.mp hm).1))
  split
  · refine congrArg List.sum (List.map_congr_left fun t hm => ?_)
    rw [val t hm]
    cases t with
    | mk src br gate => cases br <;> rfl
  · exact congrArg List.sum (List.map_congr_left fun t hm => val t hm)
end StarkGen.Bytecode.Payment.Hand
