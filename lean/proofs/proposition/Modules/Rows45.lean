import GraphValidation

theorem Packing.row_270 : Packing.checkRow 270 = true := by decide +kernel
theorem Packing.row_271 : Packing.checkRow 271 = true := by decide +kernel
theorem Packing.row_272 : Packing.checkRow 272 = true := by decide +kernel
theorem Packing.row_273 : Packing.checkRow 273 = true := by decide +kernel
theorem Packing.row_274 : Packing.checkRow 274 = true := by decide +kernel
theorem Packing.row_275 : Packing.checkRow 275 = true := by decide +kernel

theorem Packing.rows_45 (i : ℕ) (lo : 270 ≤ i) (hi : i < 276) :
    Packing.checkRow i = true := by
  have hcases : i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_270
  · exact Packing.row_271
  · exact Packing.row_272
  · exact Packing.row_273
  · exact Packing.row_274
  · exact Packing.row_275
