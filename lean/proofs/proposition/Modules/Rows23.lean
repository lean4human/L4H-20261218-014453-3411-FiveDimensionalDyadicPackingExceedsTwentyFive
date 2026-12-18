import GraphValidation

theorem Packing.row_138 : Packing.checkRow 138 = true := by decide +kernel
theorem Packing.row_139 : Packing.checkRow 139 = true := by decide +kernel
theorem Packing.row_140 : Packing.checkRow 140 = true := by decide +kernel
theorem Packing.row_141 : Packing.checkRow 141 = true := by decide +kernel
theorem Packing.row_142 : Packing.checkRow 142 = true := by decide +kernel
theorem Packing.row_143 : Packing.checkRow 143 = true := by decide +kernel

theorem Packing.rows_23 (i : ℕ) (lo : 138 ≤ i) (hi : i < 144) :
    Packing.checkRow i = true := by
  have hcases : i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_138
  · exact Packing.row_139
  · exact Packing.row_140
  · exact Packing.row_141
  · exact Packing.row_142
  · exact Packing.row_143
