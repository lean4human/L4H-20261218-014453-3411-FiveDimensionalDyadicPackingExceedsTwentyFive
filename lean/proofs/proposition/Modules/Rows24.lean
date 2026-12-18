import GraphValidation

theorem Packing.row_144 : Packing.checkRow 144 = true := by decide +kernel
theorem Packing.row_145 : Packing.checkRow 145 = true := by decide +kernel
theorem Packing.row_146 : Packing.checkRow 146 = true := by decide +kernel
theorem Packing.row_147 : Packing.checkRow 147 = true := by decide +kernel
theorem Packing.row_148 : Packing.checkRow 148 = true := by decide +kernel
theorem Packing.row_149 : Packing.checkRow 149 = true := by decide +kernel

theorem Packing.rows_24 (i : ℕ) (lo : 144 ≤ i) (hi : i < 150) :
    Packing.checkRow i = true := by
  have hcases : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_144
  · exact Packing.row_145
  · exact Packing.row_146
  · exact Packing.row_147
  · exact Packing.row_148
  · exact Packing.row_149
