import StarkGen.Bytecode.PackedProof

noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

theorem block0 : Segment e 167 183 packed0 := by
  unfold packed0
  apply single (b := 168)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 83 (by decide), hs 84 (by decide), hs 85 (by decide), hs 86 (by decide),
        hs 87 (by decide), hs 88 (by decide), hs 89 (by decide), hs 90 (by decide),
        hs 91 (by decide), hs 92 (by decide), hs 93 (by decide), hs 94 (by decide),
        hs 95 (by decide), hs 96 (by decide), hs 97 (by decide), hs 98 (by decide),
        hs 99 (by decide), hs 100 (by decide), hs 101 (by decide), hs 102 (by decide),
        hs 103 (by decide), hs 112 (by decide), hs 113 (by decide), hs 114 (by decide),
        hs 115 (by decide), hs 116 (by decide), hs 117 (by decide), hs 118 (by decide),
        hs 119 (by decide), hs 120 (by decide), hs 121 (by decide), hs 122 (by decide),
        hs 123 (by decide), hs 124 (by decide), hs 125 (by decide), hs 126 (by decide),
        hs 127 (by decide), hs 128 (by decide), hs 129 (by decide), hs 130 (by decide),
        hs 131 (by decide), hs 132 (by decide), hs 133 (by decide), hs 134 (by decide),
        hs 135 (by decide)]
    rfl
  apply single (b := 169)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 82 (by decide), hs 80 (by decide), hs 104 (by decide), hs 109 (by decide)]
    rfl
  apply single (b := 170)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 106 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 171)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 106 (by decide), hs 107 (by decide), hs 111 (by decide)]
    rfl
  apply single (b := 172)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 170 (by decide)]
    rfl
  apply single (b := 173)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 111 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 174)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 107 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 175)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 168 (by decide), hs 169 (by decide), hs 171 (by decide)]
    rfl
  apply single (b := 176)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 174 (by decide)]
    rfl
  apply single (b := 177)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 79 (by decide)]
    rfl
  apply single (b := 178)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 167 (by decide)]
    rfl
  apply single (b := 179)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 83 (by decide)]
    rfl
  apply single (b := 180)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 112 (by decide)]
    rfl
  apply single (b := 181)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 178 (by decide), hs 179 (by decide)]
    rfl
  apply single (b := 182)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 179 (by decide), hs 0 (by decide)]
    rfl
  apply single (b := 183)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 179 (by decide)]
    rfl
  exact fun _ h => h

theorem block1 : Segment e 183 199 packed1 := by
  unfold packed1
  apply single (b := 184)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 175 (by decide), hs 182 (by decide)]
    rfl
  apply single (b := 185)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 175 (by decide), hs 177 (by decide), hs 176 (by decide)]
    rfl
  apply single (b := 186)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 80 (by decide), hs 109 (by decide), hs 169 (by decide)]
    rfl
  apply single (b := 187)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 82 (by decide), hs 185 (by decide), hs 104 (by decide)]
    rfl
  apply single (b := 188)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 82 (by decide), hs 185 (by decide), hs 104 (by decide)]
    rfl
  apply single (b := 189)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 186 (by decide)]
    rfl
  apply single (b := 190)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 143 (by decide), hs 187 (by decide)]
    rfl
  apply single (b := 191)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 178 (by decide), hs 24 (by decide), hs 181 (by decide)]
    rfl
  apply single (b := 192)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 177 (by decide), hs 180 (by decide), hs 176 (by decide)]
    rfl
  apply single (b := 193)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 184 (by decide), hs 2 (by decide), hs 3 (by decide),
        hs 4 (by decide), hs 5 (by decide)]
    rfl
  apply single (b := 194)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 184 (by decide), hs 6 (by decide), hs 7 (by decide),
        hs 8 (by decide), hs 9 (by decide)]
    rfl
  apply single (b := 195)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 184 (by decide), hs 10 (by decide), hs 11 (by decide)]
    rfl
  apply single (b := 196)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 194 (by decide), hs 183 (by decide), hs 0 (by decide), hs 12 (by decide),
        hs 13 (by decide)]
    rfl
  apply single (b := 197)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 183 (by decide), hs 14 (by decide), hs 15 (by decide),
        hs 16 (by decide), hs 17 (by decide)]
    rfl
  apply single (b := 198)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 188 (by decide), hs 189 (by decide)]
    rfl
  apply single (b := 199)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 196 (by decide), hs 197 (by decide)]
    rfl
  exact fun _ h => h

theorem block2 : Segment e 199 215 packed2 := by
  unfold packed2
  apply single (b := 200)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 183 (by decide), hs 18 (by decide), hs 19 (by decide),
        hs 20 (by decide), hs 21 (by decide)]
    rfl
  apply single (b := 201)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 184 (by decide), hs 22 (by decide), hs 23 (by decide),
        hs 24 (by decide), hs 25 (by decide)]
    rfl
  apply single (b := 202)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 190 (by decide), hs 191 (by decide)]
    rfl
  apply single (b := 203)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 200 (by decide), hs 201 (by decide)]
    rfl
  apply single (b := 204)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 81 (by decide), hs 110 (by decide), hs 173 (by decide)]
    rfl
  apply single (b := 205)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 79 (by decide), hs 82 (by decide), hs 167 (by decide)]
    rfl
  apply single (b := 206)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 80 (by decide), hs 104 (by decide), hs 109 (by decide), hs 169 (by decide)]
    rfl
  apply single (b := 207)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 171 (by decide), hs 108 (by decide), hs 172 (by decide)]
    rfl
  apply single (b := 208)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 206 (by decide), hs 105 (by decide)]
    rfl
  apply single (b := 209)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 207 (by decide), hs 203 (by decide)]
    rfl
  apply single (b := 210)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 208 (by decide), hs 204 (by decide)]
    rfl
  apply single (b := 211)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 209 (by decide), hs 205 (by decide)]
    rfl
  apply single (b := 212)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 206 (by decide)]
    rfl
  apply single (b := 213)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 207 (by decide)]
    rfl
  apply single (b := 214)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 208 (by decide)]
    rfl
  apply single (b := 215)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 209 (by decide)]
    rfl
  exact fun _ h => h

theorem block3 : Segment e 215 231 packed3 := by
  unfold packed3
  apply single (b := 216)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 210 (by decide)]
    rfl
  apply single (b := 217)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 108 (by decide), hs 172 (by decide)]
    rfl
  apply single (b := 218)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 155 (by decide), hs 216 (by decide)]
    rfl
  apply single (b := 219)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 211 (by decide), hs 2 (by decide), hs 3 (by decide),
        hs 4 (by decide), hs 5 (by decide)]
    rfl
  apply single (b := 220)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 218 (by decide), hs 217 (by decide)]
    rfl
  apply single (b := 221)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 211 (by decide), hs 6 (by decide), hs 7 (by decide)]
    rfl
  apply single (b := 222)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 220 (by decide), hs 212 (by decide), hs 0 (by decide), hs 8 (by decide),
        hs 9 (by decide)]
    rfl
  apply single (b := 223)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 213 (by decide), hs 10 (by decide), hs 11 (by decide)]
    rfl
  apply single (b := 224)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 222 (by decide), hs 214 (by decide), hs 0 (by decide), hs 12 (by decide),
        hs 13 (by decide)]
    rfl
  apply single (b := 225)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 214 (by decide), hs 14 (by decide), hs 15 (by decide)]
    rfl
  apply single (b := 226)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 224 (by decide), hs 215 (by decide), hs 0 (by decide), hs 16 (by decide),
        hs 17 (by decide)]
    rfl
  apply single (b := 227)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 215 (by decide), hs 18 (by decide), hs 19 (by decide),
        hs 20 (by decide), hs 21 (by decide)]
    rfl
  apply single (b := 228)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 0 (by decide), hs 215 (by decide), hs 22 (by decide), hs 23 (by decide),
        hs 24 (by decide), hs 25 (by decide)]
    rfl
  apply single (b := 229)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 136 (by decide), hs 137 (by decide), hs 138 (by decide), hs 139 (by decide),
        hs 140 (by decide), hs 141 (by decide)]
    rfl
  apply single (b := 230)
  · intro s hs
    simp only [step]
    apply grow hs
    simp only [List.map_cons,List.map_nil]
    rw [hs 144 (by decide), hs 148 (by decide), hs 152 (by decide), hs 156 (by decide)]
    rfl
  apply single (b := 231)
  · intro s hs
    simp only [step]
    apply grow hs
    rw [hs 228 (by decide), hs 229 (by decide)]
    rfl
  exact fun _ h => h

end StarkGen.Bytecode.Payment.Hand
