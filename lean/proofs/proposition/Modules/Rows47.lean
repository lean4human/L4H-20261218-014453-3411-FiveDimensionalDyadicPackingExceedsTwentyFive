import GraphValidation

theorem Packing.row_282 : Packing.checkRow 282 = true := by decide +kernel
theorem Packing.row_283 : Packing.checkRow 283 = true := by decide +kernel
theorem Packing.row_284 : Packing.checkRow 284 = true := by decide +kernel
theorem Packing.row_285 : Packing.checkRow 285 = true := by decide +kernel
theorem Packing.row_286 : Packing.checkRow 286 = true := by decide +kernel
theorem Packing.row_287 : Packing.checkRow 287 = true := by decide +kernel

theorem Packing.rows_47 (i : ℕ) (lo : 282 ≤ i) (hi : i < 288) :
    Packing.checkRow i = true := by
  have hcases : i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_282
  · exact Packing.row_283
  · exact Packing.row_284
  · exact Packing.row_285
  · exact Packing.row_286
  · exact Packing.row_287
