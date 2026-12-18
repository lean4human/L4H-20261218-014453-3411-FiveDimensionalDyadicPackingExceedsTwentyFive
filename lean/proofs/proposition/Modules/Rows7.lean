import GraphValidation

theorem Packing.row_42 : Packing.checkRow 42 = true := by decide +kernel
theorem Packing.row_43 : Packing.checkRow 43 = true := by decide +kernel
theorem Packing.row_44 : Packing.checkRow 44 = true := by decide +kernel
theorem Packing.row_45 : Packing.checkRow 45 = true := by decide +kernel
theorem Packing.row_46 : Packing.checkRow 46 = true := by decide +kernel
theorem Packing.row_47 : Packing.checkRow 47 = true := by decide +kernel

theorem Packing.rows_7 (i : ℕ) (lo : 42 ≤ i) (hi : i < 48) :
    Packing.checkRow i = true := by
  have hcases : i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_42
  · exact Packing.row_43
  · exact Packing.row_44
  · exact Packing.row_45
  · exact Packing.row_46
  · exact Packing.row_47
