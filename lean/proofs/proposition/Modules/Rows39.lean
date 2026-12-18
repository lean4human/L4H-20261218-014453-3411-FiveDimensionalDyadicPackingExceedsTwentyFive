import GraphValidation

theorem Packing.row_234 : Packing.checkRow 234 = true := by decide +kernel
theorem Packing.row_235 : Packing.checkRow 235 = true := by decide +kernel
theorem Packing.row_236 : Packing.checkRow 236 = true := by decide +kernel
theorem Packing.row_237 : Packing.checkRow 237 = true := by decide +kernel
theorem Packing.row_238 : Packing.checkRow 238 = true := by decide +kernel
theorem Packing.row_239 : Packing.checkRow 239 = true := by decide +kernel

theorem Packing.rows_39 (i : ℕ) (lo : 234 ≤ i) (hi : i < 240) :
    Packing.checkRow i = true := by
  have hcases : i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_234
  · exact Packing.row_235
  · exact Packing.row_236
  · exact Packing.row_237
  · exact Packing.row_238
  · exact Packing.row_239
