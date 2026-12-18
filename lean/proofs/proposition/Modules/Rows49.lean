import GraphValidation

theorem Packing.row_294 : Packing.checkRow 294 = true := by decide +kernel
theorem Packing.row_295 : Packing.checkRow 295 = true := by decide +kernel
theorem Packing.row_296 : Packing.checkRow 296 = true := by decide +kernel
theorem Packing.row_297 : Packing.checkRow 297 = true := by decide +kernel
theorem Packing.row_298 : Packing.checkRow 298 = true := by decide +kernel
theorem Packing.row_299 : Packing.checkRow 299 = true := by decide +kernel

theorem Packing.rows_49 (i : ℕ) (lo : 294 ≤ i) (hi : i < 300) :
    Packing.checkRow i = true := by
  have hcases : i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_294
  · exact Packing.row_295
  · exact Packing.row_296
  · exact Packing.row_297
  · exact Packing.row_298
  · exact Packing.row_299
