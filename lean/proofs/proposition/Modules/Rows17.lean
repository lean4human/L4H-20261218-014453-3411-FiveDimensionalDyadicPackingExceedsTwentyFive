import GraphValidation

theorem Packing.row_102 : Packing.checkRow 102 = true := by decide +kernel
theorem Packing.row_103 : Packing.checkRow 103 = true := by decide +kernel
theorem Packing.row_104 : Packing.checkRow 104 = true := by decide +kernel
theorem Packing.row_105 : Packing.checkRow 105 = true := by decide +kernel
theorem Packing.row_106 : Packing.checkRow 106 = true := by decide +kernel
theorem Packing.row_107 : Packing.checkRow 107 = true := by decide +kernel

theorem Packing.rows_17 (i : ℕ) (lo : 102 ≤ i) (hi : i < 108) :
    Packing.checkRow i = true := by
  have hcases : i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_102
  · exact Packing.row_103
  · exact Packing.row_104
  · exact Packing.row_105
  · exact Packing.row_106
  · exact Packing.row_107
