import GraphValidation

theorem Packing.row_186 : Packing.checkRow 186 = true := by decide +kernel
theorem Packing.row_187 : Packing.checkRow 187 = true := by decide +kernel
theorem Packing.row_188 : Packing.checkRow 188 = true := by decide +kernel
theorem Packing.row_189 : Packing.checkRow 189 = true := by decide +kernel
theorem Packing.row_190 : Packing.checkRow 190 = true := by decide +kernel
theorem Packing.row_191 : Packing.checkRow 191 = true := by decide +kernel

theorem Packing.rows_31 (i : ℕ) (lo : 186 ≤ i) (hi : i < 192) :
    Packing.checkRow i = true := by
  have hcases : i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_186
  · exact Packing.row_187
  · exact Packing.row_188
  · exact Packing.row_189
  · exact Packing.row_190
  · exact Packing.row_191
