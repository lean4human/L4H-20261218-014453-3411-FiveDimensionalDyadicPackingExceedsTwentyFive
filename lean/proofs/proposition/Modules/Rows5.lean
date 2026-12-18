import GraphValidation

theorem Packing.row_30 : Packing.checkRow 30 = true := by decide +kernel
theorem Packing.row_31 : Packing.checkRow 31 = true := by decide +kernel
theorem Packing.row_32 : Packing.checkRow 32 = true := by decide +kernel
theorem Packing.row_33 : Packing.checkRow 33 = true := by decide +kernel
theorem Packing.row_34 : Packing.checkRow 34 = true := by decide +kernel
theorem Packing.row_35 : Packing.checkRow 35 = true := by decide +kernel

theorem Packing.rows_5 (i : ℕ) (lo : 30 ≤ i) (hi : i < 36) :
    Packing.checkRow i = true := by
  have hcases : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_30
  · exact Packing.row_31
  · exact Packing.row_32
  · exact Packing.row_33
  · exact Packing.row_34
  · exact Packing.row_35
