import GraphValidation

theorem Packing.row_36 : Packing.checkRow 36 = true := by decide +kernel
theorem Packing.row_37 : Packing.checkRow 37 = true := by decide +kernel
theorem Packing.row_38 : Packing.checkRow 38 = true := by decide +kernel
theorem Packing.row_39 : Packing.checkRow 39 = true := by decide +kernel
theorem Packing.row_40 : Packing.checkRow 40 = true := by decide +kernel
theorem Packing.row_41 : Packing.checkRow 41 = true := by decide +kernel

theorem Packing.rows_6 (i : ℕ) (lo : 36 ≤ i) (hi : i < 42) :
    Packing.checkRow i = true := by
  have hcases : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_36
  · exact Packing.row_37
  · exact Packing.row_38
  · exact Packing.row_39
  · exact Packing.row_40
  · exact Packing.row_41
