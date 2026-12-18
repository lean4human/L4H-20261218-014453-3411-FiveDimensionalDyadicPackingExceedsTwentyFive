import GraphValidation

theorem Packing.row_240 : Packing.checkRow 240 = true := by decide +kernel
theorem Packing.row_241 : Packing.checkRow 241 = true := by decide +kernel
theorem Packing.row_242 : Packing.checkRow 242 = true := by decide +kernel
theorem Packing.row_243 : Packing.checkRow 243 = true := by decide +kernel
theorem Packing.row_244 : Packing.checkRow 244 = true := by decide +kernel
theorem Packing.row_245 : Packing.checkRow 245 = true := by decide +kernel

theorem Packing.rows_40 (i : ℕ) (lo : 240 ≤ i) (hi : i < 246) :
    Packing.checkRow i = true := by
  have hcases : i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_240
  · exact Packing.row_241
  · exact Packing.row_242
  · exact Packing.row_243
  · exact Packing.row_244
  · exact Packing.row_245
