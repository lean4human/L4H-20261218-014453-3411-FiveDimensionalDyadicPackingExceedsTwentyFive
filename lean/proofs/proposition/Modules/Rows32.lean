import GraphValidation

theorem Packing.row_192 : Packing.checkRow 192 = true := by decide +kernel
theorem Packing.row_193 : Packing.checkRow 193 = true := by decide +kernel
theorem Packing.row_194 : Packing.checkRow 194 = true := by decide +kernel
theorem Packing.row_195 : Packing.checkRow 195 = true := by decide +kernel
theorem Packing.row_196 : Packing.checkRow 196 = true := by decide +kernel
theorem Packing.row_197 : Packing.checkRow 197 = true := by decide +kernel

theorem Packing.rows_32 (i : ℕ) (lo : 192 ≤ i) (hi : i < 198) :
    Packing.checkRow i = true := by
  have hcases : i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_192
  · exact Packing.row_193
  · exact Packing.row_194
  · exact Packing.row_195
  · exact Packing.row_196
  · exact Packing.row_197
