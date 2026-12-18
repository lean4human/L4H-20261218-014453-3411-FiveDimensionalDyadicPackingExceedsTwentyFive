import GraphValidation

theorem Packing.row_180 : Packing.checkRow 180 = true := by decide +kernel
theorem Packing.row_181 : Packing.checkRow 181 = true := by decide +kernel
theorem Packing.row_182 : Packing.checkRow 182 = true := by decide +kernel
theorem Packing.row_183 : Packing.checkRow 183 = true := by decide +kernel
theorem Packing.row_184 : Packing.checkRow 184 = true := by decide +kernel
theorem Packing.row_185 : Packing.checkRow 185 = true := by decide +kernel

theorem Packing.rows_30 (i : ℕ) (lo : 180 ≤ i) (hi : i < 186) :
    Packing.checkRow i = true := by
  have hcases : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_180
  · exact Packing.row_181
  · exact Packing.row_182
  · exact Packing.row_183
  · exact Packing.row_184
  · exact Packing.row_185
