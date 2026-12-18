import GraphValidation

theorem Packing.row_54 : Packing.checkRow 54 = true := by decide +kernel
theorem Packing.row_55 : Packing.checkRow 55 = true := by decide +kernel
theorem Packing.row_56 : Packing.checkRow 56 = true := by decide +kernel
theorem Packing.row_57 : Packing.checkRow 57 = true := by decide +kernel
theorem Packing.row_58 : Packing.checkRow 58 = true := by decide +kernel
theorem Packing.row_59 : Packing.checkRow 59 = true := by decide +kernel

theorem Packing.rows_9 (i : ℕ) (lo : 54 ≤ i) (hi : i < 60) :
    Packing.checkRow i = true := by
  have hcases : i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_54
  · exact Packing.row_55
  · exact Packing.row_56
  · exact Packing.row_57
  · exact Packing.row_58
  · exact Packing.row_59
