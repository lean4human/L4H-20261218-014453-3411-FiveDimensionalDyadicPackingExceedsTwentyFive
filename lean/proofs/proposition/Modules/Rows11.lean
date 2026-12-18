import GraphValidation

theorem Packing.row_66 : Packing.checkRow 66 = true := by decide +kernel
theorem Packing.row_67 : Packing.checkRow 67 = true := by decide +kernel
theorem Packing.row_68 : Packing.checkRow 68 = true := by decide +kernel
theorem Packing.row_69 : Packing.checkRow 69 = true := by decide +kernel
theorem Packing.row_70 : Packing.checkRow 70 = true := by decide +kernel
theorem Packing.row_71 : Packing.checkRow 71 = true := by decide +kernel

theorem Packing.rows_11 (i : ℕ) (lo : 66 ≤ i) (hi : i < 72) :
    Packing.checkRow i = true := by
  have hcases : i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_66
  · exact Packing.row_67
  · exact Packing.row_68
  · exact Packing.row_69
  · exact Packing.row_70
  · exact Packing.row_71
