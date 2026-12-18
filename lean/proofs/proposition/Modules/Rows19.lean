import GraphValidation

theorem Packing.row_114 : Packing.checkRow 114 = true := by decide +kernel
theorem Packing.row_115 : Packing.checkRow 115 = true := by decide +kernel
theorem Packing.row_116 : Packing.checkRow 116 = true := by decide +kernel
theorem Packing.row_117 : Packing.checkRow 117 = true := by decide +kernel
theorem Packing.row_118 : Packing.checkRow 118 = true := by decide +kernel
theorem Packing.row_119 : Packing.checkRow 119 = true := by decide +kernel

theorem Packing.rows_19 (i : ℕ) (lo : 114 ≤ i) (hi : i < 120) :
    Packing.checkRow i = true := by
  have hcases : i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_114
  · exact Packing.row_115
  · exact Packing.row_116
  · exact Packing.row_117
  · exact Packing.row_118
  · exact Packing.row_119
