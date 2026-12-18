import GraphValidation

theorem Packing.row_108 : Packing.checkRow 108 = true := by decide +kernel
theorem Packing.row_109 : Packing.checkRow 109 = true := by decide +kernel
theorem Packing.row_110 : Packing.checkRow 110 = true := by decide +kernel
theorem Packing.row_111 : Packing.checkRow 111 = true := by decide +kernel
theorem Packing.row_112 : Packing.checkRow 112 = true := by decide +kernel
theorem Packing.row_113 : Packing.checkRow 113 = true := by decide +kernel

theorem Packing.rows_18 (i : ℕ) (lo : 108 ≤ i) (hi : i < 114) :
    Packing.checkRow i = true := by
  have hcases : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_108
  · exact Packing.row_109
  · exact Packing.row_110
  · exact Packing.row_111
  · exact Packing.row_112
  · exact Packing.row_113
