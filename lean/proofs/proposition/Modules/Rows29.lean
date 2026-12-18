import GraphValidation

theorem Packing.row_174 : Packing.checkRow 174 = true := by decide +kernel
theorem Packing.row_175 : Packing.checkRow 175 = true := by decide +kernel
theorem Packing.row_176 : Packing.checkRow 176 = true := by decide +kernel
theorem Packing.row_177 : Packing.checkRow 177 = true := by decide +kernel
theorem Packing.row_178 : Packing.checkRow 178 = true := by decide +kernel
theorem Packing.row_179 : Packing.checkRow 179 = true := by decide +kernel

theorem Packing.rows_29 (i : ℕ) (lo : 174 ≤ i) (hi : i < 180) :
    Packing.checkRow i = true := by
  have hcases : i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_174
  · exact Packing.row_175
  · exact Packing.row_176
  · exact Packing.row_177
  · exact Packing.row_178
  · exact Packing.row_179
