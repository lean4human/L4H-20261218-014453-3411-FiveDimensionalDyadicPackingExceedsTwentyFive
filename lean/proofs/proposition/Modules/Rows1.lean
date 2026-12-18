import GraphValidation

theorem Packing.row_6 : Packing.checkRow 6 = true := by decide +kernel
theorem Packing.row_7 : Packing.checkRow 7 = true := by decide +kernel
theorem Packing.row_8 : Packing.checkRow 8 = true := by decide +kernel
theorem Packing.row_9 : Packing.checkRow 9 = true := by decide +kernel
theorem Packing.row_10 : Packing.checkRow 10 = true := by decide +kernel
theorem Packing.row_11 : Packing.checkRow 11 = true := by decide +kernel

theorem Packing.rows_1 (i : ℕ) (lo : 6 ≤ i) (hi : i < 12) :
    Packing.checkRow i = true := by
  have hcases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_6
  · exact Packing.row_7
  · exact Packing.row_8
  · exact Packing.row_9
  · exact Packing.row_10
  · exact Packing.row_11
