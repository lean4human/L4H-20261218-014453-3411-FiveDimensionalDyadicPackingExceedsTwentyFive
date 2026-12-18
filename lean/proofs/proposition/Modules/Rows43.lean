import GraphValidation

theorem Packing.row_258 : Packing.checkRow 258 = true := by decide +kernel
theorem Packing.row_259 : Packing.checkRow 259 = true := by decide +kernel
theorem Packing.row_260 : Packing.checkRow 260 = true := by decide +kernel
theorem Packing.row_261 : Packing.checkRow 261 = true := by decide +kernel
theorem Packing.row_262 : Packing.checkRow 262 = true := by decide +kernel
theorem Packing.row_263 : Packing.checkRow 263 = true := by decide +kernel

theorem Packing.rows_43 (i : ℕ) (lo : 258 ≤ i) (hi : i < 264) :
    Packing.checkRow i = true := by
  have hcases : i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_258
  · exact Packing.row_259
  · exact Packing.row_260
  · exact Packing.row_261
  · exact Packing.row_262
  · exact Packing.row_263
