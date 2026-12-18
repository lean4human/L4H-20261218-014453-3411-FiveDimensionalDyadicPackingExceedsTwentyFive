import GraphValidation

theorem Packing.row_48 : Packing.checkRow 48 = true := by decide +kernel
theorem Packing.row_49 : Packing.checkRow 49 = true := by decide +kernel
theorem Packing.row_50 : Packing.checkRow 50 = true := by decide +kernel
theorem Packing.row_51 : Packing.checkRow 51 = true := by decide +kernel
theorem Packing.row_52 : Packing.checkRow 52 = true := by decide +kernel
theorem Packing.row_53 : Packing.checkRow 53 = true := by decide +kernel

theorem Packing.rows_8 (i : ℕ) (lo : 48 ≤ i) (hi : i < 54) :
    Packing.checkRow i = true := by
  have hcases : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_48
  · exact Packing.row_49
  · exact Packing.row_50
  · exact Packing.row_51
  · exact Packing.row_52
  · exact Packing.row_53
