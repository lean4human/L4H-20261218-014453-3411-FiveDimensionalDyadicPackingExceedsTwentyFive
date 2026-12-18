import GraphValidation

theorem Packing.row_222 : Packing.checkRow 222 = true := by decide +kernel
theorem Packing.row_223 : Packing.checkRow 223 = true := by decide +kernel
theorem Packing.row_224 : Packing.checkRow 224 = true := by decide +kernel
theorem Packing.row_225 : Packing.checkRow 225 = true := by decide +kernel
theorem Packing.row_226 : Packing.checkRow 226 = true := by decide +kernel
theorem Packing.row_227 : Packing.checkRow 227 = true := by decide +kernel

theorem Packing.rows_37 (i : ℕ) (lo : 222 ≤ i) (hi : i < 228) :
    Packing.checkRow i = true := by
  have hcases : i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_222
  · exact Packing.row_223
  · exact Packing.row_224
  · exact Packing.row_225
  · exact Packing.row_226
  · exact Packing.row_227
