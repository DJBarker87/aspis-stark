import StarkGen.Bytecode.PackedProof

noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

theorem block4 : Segment e 231 247 packed4 := by
  unfold packed4
  apply single (b := 232)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 230 (by decide), hs 2 (by decide)]
    rfl
  apply single (b := 233)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 230 (by decide), hs 231 (by decide)]
    rfl
  apply single (b := 234)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 231 (by decide), hs 2 (by decide)]
    rfl
  apply single (b := 235)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 233 (by decide), hs 231 (by decide)]
    rfl
  apply single (b := 236)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 219 (by decide), hs 234 (by decide)]
    rfl
  apply single (b := 237)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 29 (by decide), hs 3 (by decide)]
    rfl
  apply single (b := 238)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 30 (by decide), hs 4 (by decide)]
    rfl
  apply single (b := 239)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 31 (by decide), hs 5 (by decide)]
    rfl
  apply single (b := 240)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 32 (by decide), hs 6 (by decide)]
    rfl
  apply single (b := 241)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 33 (by decide), hs 7 (by decide)]
    rfl
  apply single (b := 242)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 34 (by decide), hs 8 (by decide)]
    rfl
  apply single (b := 243)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 35 (by decide), hs 9 (by decide)]
    rfl
  apply single (b := 244)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 36 (by decide), hs 10 (by decide)]
    rfl
  apply single (b := 245)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 37 (by decide), hs 11 (by decide)]
    rfl
  apply single (b := 246)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 38 (by decide), hs 12 (by decide)]
    rfl
  apply single (b := 247)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 39 (by decide), hs 3 (by decide)]
    rfl
  exact fun _ h => h

theorem block5 : Segment e 247 263 packed5 := by
  unfold packed5
  apply single (b := 248)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 40 (by decide), hs 4 (by decide)]
    rfl
  apply single (b := 249)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 41 (by decide), hs 5 (by decide)]
    rfl
  apply single (b := 250)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 42 (by decide), hs 6 (by decide)]
    rfl
  apply single (b := 251)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 43 (by decide), hs 7 (by decide)]
    rfl
  apply single (b := 252)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 44 (by decide), hs 8 (by decide)]
    rfl
  apply single (b := 253)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 45 (by decide), hs 9 (by decide)]
    rfl
  apply single (b := 254)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 46 (by decide), hs 10 (by decide)]
    rfl
  apply single (b := 255)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 47 (by decide), hs 11 (by decide)]
    rfl
  apply single (b := 256)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 48 (by decide), hs 12 (by decide)]
    rfl
  apply single (b := 257)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 235 (by decide), hs 232 (by decide), hs 0 (by decide), hs 236 (by decide),
        hs 237 (by decide), hs 238 (by decide)]
    rfl
  apply single (b := 258)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 221 (by decide), hs 232 (by decide), hs 239 (by decide), hs 240 (by decide),
        hs 241 (by decide), hs 242 (by decide)]
    rfl
  apply single (b := 259)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 223 (by decide), hs 232 (by decide), hs 243 (by decide), hs 244 (by decide),
        hs 245 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 260)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 258 (by decide), hs 231 (by decide), hs 0 (by decide), hs 246 (by decide)]
    rfl
  apply single (b := 261)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 225 (by decide), hs 231 (by decide), hs 247 (by decide), hs 248 (by decide),
        hs 249 (by decide), hs 250 (by decide)]
    rfl
  apply single (b := 262)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 226 (by decide), hs 231 (by decide), hs 251 (by decide), hs 252 (by decide),
        hs 253 (by decide), hs 254 (by decide)]
    rfl
  apply single (b := 263)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 231 (by decide), hs 255 (by decide)]
    rfl
  exact fun _ h => h

theorem block6 : Segment e 263 279 packed6 := by
  unfold packed6
  apply single (b := 264)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 227 (by decide), hs 262 (by decide)]
    rfl
  apply single (b := 265)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 143 (by decide), hs 145 (by decide), hs 147 (by decide)]
    rfl
  apply single (b := 266)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 142 (by decide), hs 264 (by decide)]
    rfl
  apply single (b := 267)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 2 (by decide)]
    rfl
  apply single (b := 268)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 29 (by decide)]
    rfl
  apply single (b := 269)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 53 (by decide)]
    rfl
  apply single (b := 270)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 3 (by decide)]
    rfl
  apply single (b := 271)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 30 (by decide)]
    rfl
  apply single (b := 272)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 54 (by decide)]
    rfl
  apply single (b := 273)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 4 (by decide)]
    rfl
  apply single (b := 274)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 31 (by decide)]
    rfl
  apply single (b := 275)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 55 (by decide)]
    rfl
  apply single (b := 276)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 5 (by decide)]
    rfl
  apply single (b := 277)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 32 (by decide)]
    rfl
  apply single (b := 278)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 56 (by decide)]
    rfl
  apply single (b := 279)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 6 (by decide)]
    rfl
  exact fun _ h => h

theorem block7 : Segment e 279 295 packed7 := by
  unfold packed7
  apply single (b := 280)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 33 (by decide)]
    rfl
  apply single (b := 281)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 57 (by decide)]
    rfl
  apply single (b := 282)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 7 (by decide)]
    rfl
  apply single (b := 283)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 34 (by decide)]
    rfl
  apply single (b := 284)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 58 (by decide)]
    rfl
  apply single (b := 285)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 8 (by decide)]
    rfl
  apply single (b := 286)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 35 (by decide)]
    rfl
  apply single (b := 287)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 59 (by decide)]
    rfl
  apply single (b := 288)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 9 (by decide)]
    rfl
  apply single (b := 289)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 36 (by decide)]
    rfl
  apply single (b := 290)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 60 (by decide)]
    rfl
  apply single (b := 291)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 10 (by decide)]
    rfl
  apply single (b := 292)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 37 (by decide)]
    rfl
  apply single (b := 293)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 61 (by decide)]
    rfl
  apply single (b := 294)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 11 (by decide)]
    rfl
  apply single (b := 295)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 38 (by decide)]
    rfl
  exact fun _ h => h

end StarkGen.Bytecode.Payment.Hand
