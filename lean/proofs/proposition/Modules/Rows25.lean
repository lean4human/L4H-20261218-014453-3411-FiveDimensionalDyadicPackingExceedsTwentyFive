import GraphValidation

theorem Packing.row_150 : Packing.checkRow 150 = true := by decide +kernel
theorem Packing.row_151 : Packing.checkRow 151 = true := by decide +kernel
theorem Packing.row_152 : Packing.checkRow 152 = true := by decide +kernel
theorem Packing.row_153 : Packing.checkRow 153 = true := by decide +kernel
theorem Packing.row_154 : Packing.checkRow 154 = true := by decide +kernel
theorem Packing.row_155 : Packing.checkRow 155 = true := by decide +kernel

theorem Packing.rows_25 (i : ℕ) (lo : 150 ≤ i) (hi : i < 156) :
    Packing.checkRow i = true := by
  have hcases : i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_150
  · exact Packing.row_151
  · exact Packing.row_152
  · exact Packing.row_153
  · exact Packing.row_154
  · exact Packing.row_155
