import GraphValidation

theorem Packing.row_90 : Packing.checkRow 90 = true := by decide +kernel
theorem Packing.row_91 : Packing.checkRow 91 = true := by decide +kernel
theorem Packing.row_92 : Packing.checkRow 92 = true := by decide +kernel
theorem Packing.row_93 : Packing.checkRow 93 = true := by decide +kernel
theorem Packing.row_94 : Packing.checkRow 94 = true := by decide +kernel
theorem Packing.row_95 : Packing.checkRow 95 = true := by decide +kernel

theorem Packing.rows_15 (i : ℕ) (lo : 90 ≤ i) (hi : i < 96) :
    Packing.checkRow i = true := by
  have hcases : i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_90
  · exact Packing.row_91
  · exact Packing.row_92
  · exact Packing.row_93
  · exact Packing.row_94
  · exact Packing.row_95
