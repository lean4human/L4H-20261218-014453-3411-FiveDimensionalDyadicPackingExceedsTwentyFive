import GraphValidation

theorem Packing.row_96 : Packing.checkRow 96 = true := by decide +kernel
theorem Packing.row_97 : Packing.checkRow 97 = true := by decide +kernel
theorem Packing.row_98 : Packing.checkRow 98 = true := by decide +kernel
theorem Packing.row_99 : Packing.checkRow 99 = true := by decide +kernel
theorem Packing.row_100 : Packing.checkRow 100 = true := by decide +kernel
theorem Packing.row_101 : Packing.checkRow 101 = true := by decide +kernel

theorem Packing.rows_16 (i : ℕ) (lo : 96 ≤ i) (hi : i < 102) :
    Packing.checkRow i = true := by
  have hcases : i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_96
  · exact Packing.row_97
  · exact Packing.row_98
  · exact Packing.row_99
  · exact Packing.row_100
  · exact Packing.row_101
