import StarkGen.Bytecode.PackedProof

noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

theorem block12 : Segment e 389 405 packed12 := by
  unfold packed12
  apply single (b := 390)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 356 (by decide), hs 357 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 391)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 358 (by decide), hs 381 (by decide)]
    rfl
  apply single (b := 392)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 390 (by decide), hs 387 (by decide)]
    rfl
  apply single (b := 393)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 154 (by decide), hs 391 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 394)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 358 (by decide), hs 382 (by decide)]
    rfl
  apply single (b := 395)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 393 (by decide), hs 388 (by decide)]
    rfl
  apply single (b := 396)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 154 (by decide), hs 394 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 397)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 358 (by decide), hs 383 (by decide)]
    rfl
  apply single (b := 398)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 396 (by decide), hs 389 (by decide)]
    rfl
  apply single (b := 399)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 154 (by decide), hs 397 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 400)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 359 (by decide), hs 360 (by decide), hs 361 (by decide), hs 362 (by decide)]
    rfl
  apply single (b := 401)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 363 (by decide), hs 364 (by decide), hs 365 (by decide), hs 366 (by decide)]
    rfl
  apply single (b := 402)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 367 (by decide), hs 368 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 403)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 369 (by decide), hs 384 (by decide)]
    rfl
  apply single (b := 404)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 402 (by decide), hs 399 (by decide)]
    rfl
  apply single (b := 405)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 403 (by decide), hs 392 (by decide)]
    rfl
  exact fun _ h => h

theorem block13 : Segment e 405 421 packed13 := by
  unfold packed13
  apply single (b := 406)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 369 (by decide), hs 385 (by decide)]
    rfl
  apply single (b := 407)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 405 (by decide), hs 400 (by decide)]
    rfl
  apply single (b := 408)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 406 (by decide), hs 395 (by decide)]
    rfl
  apply single (b := 409)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 369 (by decide), hs 386 (by decide)]
    rfl
  apply single (b := 410)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 408 (by decide), hs 401 (by decide)]
    rfl
  apply single (b := 411)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 409 (by decide), hs 398 (by decide)]
    rfl
  apply single (b := 412)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 370 (by decide), hs 371 (by decide), hs 372 (by decide), hs 373 (by decide)]
    rfl
  apply single (b := 413)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 374 (by decide), hs 375 (by decide), hs 376 (by decide), hs 377 (by decide)]
    rfl
  apply single (b := 414)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 378 (by decide), hs 379 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 415)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 380 (by decide), hs 381 (by decide)]
    rfl
  apply single (b := 416)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 414 (by decide), hs 411 (by decide)]
    rfl
  apply single (b := 417)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 415 (by decide), hs 404 (by decide)]
    rfl
  apply single (b := 418)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 380 (by decide), hs 382 (by decide)]
    rfl
  apply single (b := 419)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 417 (by decide), hs 412 (by decide)]
    rfl
  apply single (b := 420)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 418 (by decide), hs 407 (by decide)]
    rfl
  apply single (b := 421)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 380 (by decide), hs 383 (by decide)]
    rfl
  exact fun _ h => h

theorem block14 : Segment e 421 437 packed14 := by
  unfold packed14
  apply single (b := 422)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 420 (by decide), hs 413 (by decide)]
    rfl
  apply single (b := 423)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 421 (by decide), hs 410 (by decide)]
    rfl
  apply single (b := 424)
  · intro s hs
    simp only [step]
    apply grow hs
    rfl
  apply single (b := 425)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 9 (by decide), hs 423 (by decide)]
    rfl
  apply single (b := 426)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 81 (by decide), hs 155 (by decide)]
    rfl
  apply single (b := 427)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 425 (by decide), hs 424 (by decide)]
    rfl
  apply single (b := 428)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 110 (by decide), hs 155 (by decide)]
    rfl
  apply single (b := 429)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 427 (by decide), hs 424 (by decide)]
    rfl
  apply single (b := 430)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 107 (by decide), hs 155 (by decide)]
    rfl
  apply single (b := 431)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 429 (by decide), hs 424 (by decide)]
    rfl
  apply single (b := 432)
  · intro s hs
    simp only [step]
    apply grow hs
    rfl
  apply single (b := 433)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 12 (by decide), hs 431 (by decide)]
    rfl
  apply single (b := 434)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 142 (by decide), hs 145 (by decide)]
    rfl
  apply single (b := 435)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 433 (by decide), hs 432 (by decide)]
    rfl
  apply single (b := 436)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 430 (by decide), hs 434 (by decide)]
    rfl
  apply single (b := 437)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 428 (by decide), hs 435 (by decide)]
    rfl
  exact fun _ h => h

theorem block15 : Segment e 437 439 packed15 := by
  unfold packed15
  apply single (b := 438)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 426 (by decide), hs 436 (by decide)]
    rfl
  apply single (b := 439)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 422 (by decide), hs 437 (by decide)]
    rfl
  exact fun _ h => h

end StarkGen.Bytecode.Payment.Hand
