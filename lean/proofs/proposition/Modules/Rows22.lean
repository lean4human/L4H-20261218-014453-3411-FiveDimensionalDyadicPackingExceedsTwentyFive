import GraphValidation

theorem Packing.row_132 : Packing.checkRow 132 = true := by decide +kernel
theorem Packing.row_133 : Packing.checkRow 133 = true := by decide +kernel
theorem Packing.row_134 : Packing.checkRow 134 = true := by decide +kernel
theorem Packing.row_135 : Packing.checkRow 135 = true := by decide +kernel
theorem Packing.row_136 : Packing.checkRow 136 = true := by decide +kernel
theorem Packing.row_137 : Packing.checkRow 137 = true := by decide +kernel

theorem Packing.rows_22 (i : ℕ) (lo : 132 ≤ i) (hi : i < 138) :
    Packing.checkRow i = true := by
  have hcases : i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_132
  · exact Packing.row_133
  · exact Packing.row_134
  · exact Packing.row_135
  · exact Packing.row_136
  · exact Packing.row_137
