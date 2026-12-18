import GraphValidation

theorem Packing.row_120 : Packing.checkRow 120 = true := by decide +kernel
theorem Packing.row_121 : Packing.checkRow 121 = true := by decide +kernel
theorem Packing.row_122 : Packing.checkRow 122 = true := by decide +kernel
theorem Packing.row_123 : Packing.checkRow 123 = true := by decide +kernel
theorem Packing.row_124 : Packing.checkRow 124 = true := by decide +kernel
theorem Packing.row_125 : Packing.checkRow 125 = true := by decide +kernel

theorem Packing.rows_20 (i : ℕ) (lo : 120 ≤ i) (hi : i < 126) :
    Packing.checkRow i = true := by
  have hcases : i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_120
  · exact Packing.row_121
  · exact Packing.row_122
  · exact Packing.row_123
  · exact Packing.row_124
  · exact Packing.row_125
