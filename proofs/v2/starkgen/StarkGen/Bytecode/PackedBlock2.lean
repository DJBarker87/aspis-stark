import StarkGen.Bytecode.PackedProof

noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

theorem block8 : Segment e 295 311 packed8 := by
  unfold packed8
  apply single (b := 296)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 62 (by decide)]
    rfl
  apply single (b := 297)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 2 (by decide), hs 29 (by decide), hs 53 (by decide), hs 3 (by decide),
        hs 30 (by decide), hs 54 (by decide), hs 4 (by decide), hs 31 (by decide),
        hs 55 (by decide), hs 5 (by decide), hs 32 (by decide), hs 56 (by decide),
        hs 6 (by decide), hs 33 (by decide), hs 57 (by decide), hs 7 (by decide),
        hs 34 (by decide), hs 58 (by decide), hs 8 (by decide), hs 35 (by decide),
        hs 59 (by decide), hs 9 (by decide), hs 36 (by decide), hs 60 (by decide),
        hs 10 (by decide), hs 37 (by decide), hs 61 (by decide), hs 11 (by decide),
        hs 38 (by decide), hs 62 (by decide)]
    rfl
  apply single (b := 298)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 12 (by decide), hs 296 (by decide)]
    rfl
  apply single (b := 299)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 266 (by decide), hs 269 (by decide),
        hs 272 (by decide), hs 275 (by decide)]
    rfl
  apply single (b := 300)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 278 (by decide), hs 281 (by decide),
        hs 284 (by decide), hs 287 (by decide)]
    rfl
  apply single (b := 301)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 290 (by decide), hs 293 (by decide),
        hs 267 (by decide), hs 270 (by decide)]
    rfl
  apply single (b := 302)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 273 (by decide), hs 276 (by decide),
        hs 279 (by decide), hs 282 (by decide)]
    rfl
  apply single (b := 303)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 285 (by decide), hs 288 (by decide),
        hs 291 (by decide), hs 294 (by decide)]
    rfl
  apply single (b := 304)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 268 (by decide), hs 271 (by decide),
        hs 274 (by decide), hs 277 (by decide)]
    rfl
  apply single (b := 305)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 280 (by decide), hs 283 (by decide),
        hs 286 (by decide), hs 289 (by decide)]
    rfl
  apply single (b := 306)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 265 (by decide), hs 292 (by decide), hs 295 (by decide),
        hs 297 (by decide), hs 39 (by decide)]
    rfl
  apply single (b := 307)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 265 (by decide), hs 63 (by decide)]
    rfl
  apply single (b := 308)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 142 (by decide), hs 149 (by decide)]
    rfl
  apply single (b := 309)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 12 (by decide)]
    rfl
  apply single (b := 310)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 13 (by decide)]
    rfl
  apply single (b := 311)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 14 (by decide)]
    rfl
  exact fun _ h => h

theorem block9 : Segment e 311 327 packed9 := by
  unfold packed9
  apply single (b := 312)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 15 (by decide)]
    rfl
  apply single (b := 313)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 16 (by decide)]
    rfl
  apply single (b := 314)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 17 (by decide)]
    rfl
  apply single (b := 315)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 18 (by decide)]
    rfl
  apply single (b := 316)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 19 (by decide)]
    rfl
  apply single (b := 317)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 20 (by decide)]
    rfl
  apply single (b := 318)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 39 (by decide)]
    rfl
  apply single (b := 319)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 40 (by decide)]
    rfl
  apply single (b := 320)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 41 (by decide)]
    rfl
  apply single (b := 321)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 42 (by decide)]
    rfl
  apply single (b := 322)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 43 (by decide)]
    rfl
  apply single (b := 323)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 44 (by decide)]
    rfl
  apply single (b := 324)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide),
        hs 9 (by decide), hs 10 (by decide), hs 11 (by decide), hs 12 (by decide),
        hs 13 (by decide), hs 14 (by decide), hs 15 (by decide), hs 16 (by decide),
        hs 17 (by decide), hs 18 (by decide), hs 19 (by decide), hs 20 (by decide),
        hs 31 (by decide), hs 32 (by decide), hs 33 (by decide), hs 34 (by decide),
        hs 35 (by decide), hs 36 (by decide), hs 37 (by decide), hs 38 (by decide),
        hs 39 (by decide), hs 40 (by decide), hs 41 (by decide), hs 42 (by decide),
        hs 43 (by decide), hs 44 (by decide)]
    rfl
  apply single (b := 325)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 4 (by decide), hs 323 (by decide)]
    rfl
  apply single (b := 326)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 298 (by decide), hs 307 (by decide), hs 275 (by decide), hs 278 (by decide),
        hs 281 (by decide), hs 284 (by decide)]
    rfl
  apply single (b := 327)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 299 (by decide), hs 307 (by decide), hs 287 (by decide), hs 290 (by decide),
        hs 293 (by decide), hs 308 (by decide)]
    rfl
  exact fun _ h => h

theorem block10 : Segment e 327 343 packed10 := by
  unfold packed10
  apply single (b := 328)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 300 (by decide), hs 307 (by decide), hs 309 (by decide), hs 310 (by decide),
        hs 311 (by decide), hs 312 (by decide)]
    rfl
  apply single (b := 329)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 301 (by decide), hs 307 (by decide), hs 313 (by decide), hs 314 (by decide),
        hs 315 (by decide), hs 316 (by decide)]
    rfl
  apply single (b := 330)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 302 (by decide), hs 307 (by decide), hs 273 (by decide), hs 276 (by decide),
        hs 279 (by decide), hs 282 (by decide)]
    rfl
  apply single (b := 331)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 303 (by decide), hs 307 (by decide), hs 285 (by decide), hs 288 (by decide),
        hs 291 (by decide), hs 294 (by decide)]
    rfl
  apply single (b := 332)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 304 (by decide), hs 307 (by decide), hs 317 (by decide), hs 318 (by decide),
        hs 319 (by decide), hs 320 (by decide)]
    rfl
  apply single (b := 333)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 305 (by decide), hs 307 (by decide), hs 321 (by decide), hs 322 (by decide),
        hs 324 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 334)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 2 (by decide), hs 3 (by decide)]
    rfl
  apply single (b := 335)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 333 (by decide), hs 4 (by decide)]
    rfl
  apply single (b := 336)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 307 (by decide), hs 334 (by decide)]
    rfl
  apply single (b := 337)
  · intro s hs
    simp only [step]
    apply grow hs
    rfl
  apply single (b := 338)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 29 (by decide), hs 30 (by decide)]
    rfl
  apply single (b := 339)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 337 (by decide), hs 336 (by decide)]
    rfl
  apply single (b := 340)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 307 (by decide), hs 338 (by decide)]
    rfl
  apply single (b := 341)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 335 (by decide), hs 339 (by decide)]
    rfl
  apply single (b := 342)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 306 (by decide), hs 340 (by decide)]
    rfl
  apply single (b := 343)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 142 (by decide), hs 152 (by decide)]
    rfl
  exact fun _ h => h

theorem block11 : Segment e 343 389 packed11 := by
  unfold packed11
  apply single (b := 344)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 2 (by decide)]
    rfl
  apply single (b := 345)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 1 (by decide), hs 2 (by decide)]
    rfl
  apply single (b := 346)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 3 (by decide), hs 344 (by decide)]
    rfl
  apply single (b := 347)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 192 (by decide), hs 342 (by decide), hs 343 (by decide), hs 345 (by decide),
        hs 0 (by decide)]
    rfl
  apply single (b := 348)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 112 (by decide), hs 113 (by decide), hs 114 (by decide), hs 115 (by decide),
        hs 116 (by decide), hs 117 (by decide), hs 118 (by decide), hs 119 (by decide),
        hs 120 (by decide), hs 121 (by decide), hs 122 (by decide), hs 123 (by decide),
        hs 124 (by decide), hs 125 (by decide), hs 126 (by decide), hs 127 (by decide),
        hs 128 (by decide), hs 129 (by decide), hs 130 (by decide), hs 131 (by decide)]
    rfl
  apply single (b := 359)
  · intro s hs
    apply dot_eq s _ _ hs (by decide)
    intro j hj
    interval_cases j <;> rfl
  apply single (b := 370)
  · intro s hs
    apply dot_eq s _ _ hs (by decide)
    intro j hj
    interval_cases j <;> rfl
  apply single (b := 381)
  · intro s hs
    apply dot_eq s _ _ hs (by decide)
    intro j hj
    interval_cases j <;> rfl
  apply single (b := 382)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 2 (by decide), hs 3 (by decide), hs 4 (by decide), hs 5 (by decide)]
    rfl
  apply single (b := 383)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide)]
    rfl
  apply single (b := 384)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 10 (by decide), hs 11 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 385)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 12 (by decide), hs 13 (by decide), hs 14 (by decide), hs 15 (by decide)]
    rfl
  apply single (b := 386)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 16 (by decide), hs 17 (by decide), hs 18 (by decide), hs 19 (by decide)]
    rfl
  apply single (b := 387)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 20 (by decide), hs 21 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 388)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 348 (by decide), hs 349 (by decide), hs 350 (by decide), hs 351 (by decide)]
    rfl
  apply single (b := 389)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 352 (by decide), hs 353 (by decide), hs 354 (by decide), hs 355 (by decide)]
    rfl
  exact fun _ h => h

end StarkGen.Bytecode.Payment.Hand
