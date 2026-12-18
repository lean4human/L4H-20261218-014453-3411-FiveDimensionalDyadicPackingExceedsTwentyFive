import GraphValidation

theorem Packing.row_162 : Packing.checkRow 162 = true := by decide +kernel
theorem Packing.row_163 : Packing.checkRow 163 = true := by decide +kernel
theorem Packing.row_164 : Packing.checkRow 164 = true := by decide +kernel
theorem Packing.row_165 : Packing.checkRow 165 = true := by decide +kernel
theorem Packing.row_166 : Packing.checkRow 166 = true := by decide +kernel
theorem Packing.row_167 : Packing.checkRow 167 = true := by decide +kernel

theorem Packing.rows_27 (i : ℕ) (lo : 162 ≤ i) (hi : i < 168) :
    Packing.checkRow i = true := by
  have hcases : i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_162
  · exact Packing.row_163
  · exact Packing.row_164
  · exact Packing.row_165
  · exact Packing.row_166
  · exact Packing.row_167
