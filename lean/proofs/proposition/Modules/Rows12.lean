import GraphValidation

theorem Packing.row_72 : Packing.checkRow 72 = true := by decide +kernel
theorem Packing.row_73 : Packing.checkRow 73 = true := by decide +kernel
theorem Packing.row_74 : Packing.checkRow 74 = true := by decide +kernel
theorem Packing.row_75 : Packing.checkRow 75 = true := by decide +kernel
theorem Packing.row_76 : Packing.checkRow 76 = true := by decide +kernel
theorem Packing.row_77 : Packing.checkRow 77 = true := by decide +kernel

theorem Packing.rows_12 (i : ℕ) (lo : 72 ≤ i) (hi : i < 78) :
    Packing.checkRow i = true := by
  have hcases : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_72
  · exact Packing.row_73
  · exact Packing.row_74
  · exact Packing.row_75
  · exact Packing.row_76
  · exact Packing.row_77
