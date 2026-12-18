import GraphValidation

theorem Packing.row_228 : Packing.checkRow 228 = true := by decide +kernel
theorem Packing.row_229 : Packing.checkRow 229 = true := by decide +kernel
theorem Packing.row_230 : Packing.checkRow 230 = true := by decide +kernel
theorem Packing.row_231 : Packing.checkRow 231 = true := by decide +kernel
theorem Packing.row_232 : Packing.checkRow 232 = true := by decide +kernel
theorem Packing.row_233 : Packing.checkRow 233 = true := by decide +kernel

theorem Packing.rows_38 (i : ℕ) (lo : 228 ≤ i) (hi : i < 234) :
    Packing.checkRow i = true := by
  have hcases : i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_228
  · exact Packing.row_229
  · exact Packing.row_230
  · exact Packing.row_231
  · exact Packing.row_232
  · exact Packing.row_233
