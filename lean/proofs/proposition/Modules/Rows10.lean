import GraphValidation

theorem Packing.row_60 : Packing.checkRow 60 = true := by decide +kernel
theorem Packing.row_61 : Packing.checkRow 61 = true := by decide +kernel
theorem Packing.row_62 : Packing.checkRow 62 = true := by decide +kernel
theorem Packing.row_63 : Packing.checkRow 63 = true := by decide +kernel
theorem Packing.row_64 : Packing.checkRow 64 = true := by decide +kernel
theorem Packing.row_65 : Packing.checkRow 65 = true := by decide +kernel

theorem Packing.rows_10 (i : ℕ) (lo : 60 ≤ i) (hi : i < 66) :
    Packing.checkRow i = true := by
  have hcases : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_60
  · exact Packing.row_61
  · exact Packing.row_62
  · exact Packing.row_63
  · exact Packing.row_64
  · exact Packing.row_65
