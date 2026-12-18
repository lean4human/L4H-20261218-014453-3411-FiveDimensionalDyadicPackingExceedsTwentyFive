import GraphValidation

theorem Packing.row_84 : Packing.checkRow 84 = true := by decide +kernel
theorem Packing.row_85 : Packing.checkRow 85 = true := by decide +kernel
theorem Packing.row_86 : Packing.checkRow 86 = true := by decide +kernel
theorem Packing.row_87 : Packing.checkRow 87 = true := by decide +kernel
theorem Packing.row_88 : Packing.checkRow 88 = true := by decide +kernel
theorem Packing.row_89 : Packing.checkRow 89 = true := by decide +kernel

theorem Packing.rows_14 (i : ℕ) (lo : 84 ≤ i) (hi : i < 90) :
    Packing.checkRow i = true := by
  have hcases : i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_84
  · exact Packing.row_85
  · exact Packing.row_86
  · exact Packing.row_87
  · exact Packing.row_88
  · exact Packing.row_89
