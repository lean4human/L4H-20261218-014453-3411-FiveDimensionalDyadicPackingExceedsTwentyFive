import GraphValidation

theorem Packing.row_18 : Packing.checkRow 18 = true := by decide +kernel
theorem Packing.row_19 : Packing.checkRow 19 = true := by decide +kernel
theorem Packing.row_20 : Packing.checkRow 20 = true := by decide +kernel
theorem Packing.row_21 : Packing.checkRow 21 = true := by decide +kernel
theorem Packing.row_22 : Packing.checkRow 22 = true := by decide +kernel
theorem Packing.row_23 : Packing.checkRow 23 = true := by decide +kernel

theorem Packing.rows_3 (i : ℕ) (lo : 18 ≤ i) (hi : i < 24) :
    Packing.checkRow i = true := by
  have hcases : i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_18
  · exact Packing.row_19
  · exact Packing.row_20
  · exact Packing.row_21
  · exact Packing.row_22
  · exact Packing.row_23
