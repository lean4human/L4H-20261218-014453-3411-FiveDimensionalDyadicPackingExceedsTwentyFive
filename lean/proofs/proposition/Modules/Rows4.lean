import GraphValidation

theorem Packing.row_24 : Packing.checkRow 24 = true := by decide +kernel
theorem Packing.row_25 : Packing.checkRow 25 = true := by decide +kernel
theorem Packing.row_26 : Packing.checkRow 26 = true := by decide +kernel
theorem Packing.row_27 : Packing.checkRow 27 = true := by decide +kernel
theorem Packing.row_28 : Packing.checkRow 28 = true := by decide +kernel
theorem Packing.row_29 : Packing.checkRow 29 = true := by decide +kernel

theorem Packing.rows_4 (i : ℕ) (lo : 24 ≤ i) (hi : i < 30) :
    Packing.checkRow i = true := by
  have hcases : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_24
  · exact Packing.row_25
  · exact Packing.row_26
  · exact Packing.row_27
  · exact Packing.row_28
  · exact Packing.row_29
