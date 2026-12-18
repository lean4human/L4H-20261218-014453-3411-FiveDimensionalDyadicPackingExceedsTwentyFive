import GraphValidation

theorem Packing.row_12 : Packing.checkRow 12 = true := by decide +kernel
theorem Packing.row_13 : Packing.checkRow 13 = true := by decide +kernel
theorem Packing.row_14 : Packing.checkRow 14 = true := by decide +kernel
theorem Packing.row_15 : Packing.checkRow 15 = true := by decide +kernel
theorem Packing.row_16 : Packing.checkRow 16 = true := by decide +kernel
theorem Packing.row_17 : Packing.checkRow 17 = true := by decide +kernel

theorem Packing.rows_2 (i : ℕ) (lo : 12 ≤ i) (hi : i < 18) :
    Packing.checkRow i = true := by
  have hcases : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_12
  · exact Packing.row_13
  · exact Packing.row_14
  · exact Packing.row_15
  · exact Packing.row_16
  · exact Packing.row_17
