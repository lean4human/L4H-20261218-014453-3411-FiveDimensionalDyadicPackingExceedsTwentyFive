import GraphValidation

theorem Packing.row_246 : Packing.checkRow 246 = true := by decide +kernel
theorem Packing.row_247 : Packing.checkRow 247 = true := by decide +kernel
theorem Packing.row_248 : Packing.checkRow 248 = true := by decide +kernel
theorem Packing.row_249 : Packing.checkRow 249 = true := by decide +kernel
theorem Packing.row_250 : Packing.checkRow 250 = true := by decide +kernel
theorem Packing.row_251 : Packing.checkRow 251 = true := by decide +kernel

theorem Packing.rows_41 (i : ℕ) (lo : 246 ≤ i) (hi : i < 252) :
    Packing.checkRow i = true := by
  have hcases : i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_246
  · exact Packing.row_247
  · exact Packing.row_248
  · exact Packing.row_249
  · exact Packing.row_250
  · exact Packing.row_251
