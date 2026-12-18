import GraphValidation

theorem Packing.row_156 : Packing.checkRow 156 = true := by decide +kernel
theorem Packing.row_157 : Packing.checkRow 157 = true := by decide +kernel
theorem Packing.row_158 : Packing.checkRow 158 = true := by decide +kernel
theorem Packing.row_159 : Packing.checkRow 159 = true := by decide +kernel
theorem Packing.row_160 : Packing.checkRow 160 = true := by decide +kernel
theorem Packing.row_161 : Packing.checkRow 161 = true := by decide +kernel

theorem Packing.rows_26 (i : ℕ) (lo : 156 ≤ i) (hi : i < 162) :
    Packing.checkRow i = true := by
  have hcases : i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_156
  · exact Packing.row_157
  · exact Packing.row_158
  · exact Packing.row_159
  · exact Packing.row_160
  · exact Packing.row_161
