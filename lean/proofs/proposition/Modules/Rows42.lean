import GraphValidation

theorem Packing.row_252 : Packing.checkRow 252 = true := by decide +kernel
theorem Packing.row_253 : Packing.checkRow 253 = true := by decide +kernel
theorem Packing.row_254 : Packing.checkRow 254 = true := by decide +kernel
theorem Packing.row_255 : Packing.checkRow 255 = true := by decide +kernel
theorem Packing.row_256 : Packing.checkRow 256 = true := by decide +kernel
theorem Packing.row_257 : Packing.checkRow 257 = true := by decide +kernel

theorem Packing.rows_42 (i : ℕ) (lo : 252 ≤ i) (hi : i < 258) :
    Packing.checkRow i = true := by
  have hcases : i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_252
  · exact Packing.row_253
  · exact Packing.row_254
  · exact Packing.row_255
  · exact Packing.row_256
  · exact Packing.row_257
