import GraphValidation

theorem Packing.row_168 : Packing.checkRow 168 = true := by decide +kernel
theorem Packing.row_169 : Packing.checkRow 169 = true := by decide +kernel
theorem Packing.row_170 : Packing.checkRow 170 = true := by decide +kernel
theorem Packing.row_171 : Packing.checkRow 171 = true := by decide +kernel
theorem Packing.row_172 : Packing.checkRow 172 = true := by decide +kernel
theorem Packing.row_173 : Packing.checkRow 173 = true := by decide +kernel

theorem Packing.rows_28 (i : ℕ) (lo : 168 ≤ i) (hi : i < 174) :
    Packing.checkRow i = true := by
  have hcases : i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_168
  · exact Packing.row_169
  · exact Packing.row_170
  · exact Packing.row_171
  · exact Packing.row_172
  · exact Packing.row_173
