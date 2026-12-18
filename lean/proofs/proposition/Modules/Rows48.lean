import GraphValidation

theorem Packing.row_288 : Packing.checkRow 288 = true := by decide +kernel
theorem Packing.row_289 : Packing.checkRow 289 = true := by decide +kernel
theorem Packing.row_290 : Packing.checkRow 290 = true := by decide +kernel
theorem Packing.row_291 : Packing.checkRow 291 = true := by decide +kernel
theorem Packing.row_292 : Packing.checkRow 292 = true := by decide +kernel
theorem Packing.row_293 : Packing.checkRow 293 = true := by decide +kernel

theorem Packing.rows_48 (i : ℕ) (lo : 288 ≤ i) (hi : i < 294) :
    Packing.checkRow i = true := by
  have hcases : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_288
  · exact Packing.row_289
  · exact Packing.row_290
  · exact Packing.row_291
  · exact Packing.row_292
  · exact Packing.row_293
