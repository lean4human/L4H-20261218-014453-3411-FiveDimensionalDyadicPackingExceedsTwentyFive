import GraphValidation

theorem Packing.row_126 : Packing.checkRow 126 = true := by decide +kernel
theorem Packing.row_127 : Packing.checkRow 127 = true := by decide +kernel
theorem Packing.row_128 : Packing.checkRow 128 = true := by decide +kernel
theorem Packing.row_129 : Packing.checkRow 129 = true := by decide +kernel
theorem Packing.row_130 : Packing.checkRow 130 = true := by decide +kernel
theorem Packing.row_131 : Packing.checkRow 131 = true := by decide +kernel

theorem Packing.rows_21 (i : ℕ) (lo : 126 ≤ i) (hi : i < 132) :
    Packing.checkRow i = true := by
  have hcases : i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_126
  · exact Packing.row_127
  · exact Packing.row_128
  · exact Packing.row_129
  · exact Packing.row_130
  · exact Packing.row_131
