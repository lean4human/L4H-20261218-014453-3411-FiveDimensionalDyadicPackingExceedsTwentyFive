import GraphValidation

theorem Packing.row_264 : Packing.checkRow 264 = true := by decide +kernel
theorem Packing.row_265 : Packing.checkRow 265 = true := by decide +kernel
theorem Packing.row_266 : Packing.checkRow 266 = true := by decide +kernel
theorem Packing.row_267 : Packing.checkRow 267 = true := by decide +kernel
theorem Packing.row_268 : Packing.checkRow 268 = true := by decide +kernel
theorem Packing.row_269 : Packing.checkRow 269 = true := by decide +kernel

theorem Packing.rows_44 (i : ℕ) (lo : 264 ≤ i) (hi : i < 270) :
    Packing.checkRow i = true := by
  have hcases : i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_264
  · exact Packing.row_265
  · exact Packing.row_266
  · exact Packing.row_267
  · exact Packing.row_268
  · exact Packing.row_269
