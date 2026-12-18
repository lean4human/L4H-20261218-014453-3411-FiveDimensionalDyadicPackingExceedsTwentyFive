import GraphValidation

theorem Packing.row_78 : Packing.checkRow 78 = true := by decide +kernel
theorem Packing.row_79 : Packing.checkRow 79 = true := by decide +kernel
theorem Packing.row_80 : Packing.checkRow 80 = true := by decide +kernel
theorem Packing.row_81 : Packing.checkRow 81 = true := by decide +kernel
theorem Packing.row_82 : Packing.checkRow 82 = true := by decide +kernel
theorem Packing.row_83 : Packing.checkRow 83 = true := by decide +kernel

theorem Packing.rows_13 (i : ℕ) (lo : 78 ≤ i) (hi : i < 84) :
    Packing.checkRow i = true := by
  have hcases : i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_78
  · exact Packing.row_79
  · exact Packing.row_80
  · exact Packing.row_81
  · exact Packing.row_82
  · exact Packing.row_83
