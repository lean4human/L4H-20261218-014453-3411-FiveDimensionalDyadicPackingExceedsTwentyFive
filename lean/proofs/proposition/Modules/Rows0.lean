import GraphValidation

theorem Packing.row_0 : Packing.checkRow 0 = true := by decide +kernel
theorem Packing.row_1 : Packing.checkRow 1 = true := by decide +kernel
theorem Packing.row_2 : Packing.checkRow 2 = true := by decide +kernel
theorem Packing.row_3 : Packing.checkRow 3 = true := by decide +kernel
theorem Packing.row_4 : Packing.checkRow 4 = true := by decide +kernel
theorem Packing.row_5 : Packing.checkRow 5 = true := by decide +kernel

theorem Packing.rows_0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 6) :
    Packing.checkRow i = true := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_0
  · exact Packing.row_1
  · exact Packing.row_2
  · exact Packing.row_3
  · exact Packing.row_4
  · exact Packing.row_5
