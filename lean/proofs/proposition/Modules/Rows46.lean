import GraphValidation

theorem Packing.row_276 : Packing.checkRow 276 = true := by decide +kernel
theorem Packing.row_277 : Packing.checkRow 277 = true := by decide +kernel
theorem Packing.row_278 : Packing.checkRow 278 = true := by decide +kernel
theorem Packing.row_279 : Packing.checkRow 279 = true := by decide +kernel
theorem Packing.row_280 : Packing.checkRow 280 = true := by decide +kernel
theorem Packing.row_281 : Packing.checkRow 281 = true := by decide +kernel

theorem Packing.rows_46 (i : ℕ) (lo : 276 ≤ i) (hi : i < 282) :
    Packing.checkRow i = true := by
  have hcases : i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_276
  · exact Packing.row_277
  · exact Packing.row_278
  · exact Packing.row_279
  · exact Packing.row_280
  · exact Packing.row_281
