import GraphValidation

theorem Packing.row_204 : Packing.checkRow 204 = true := by decide +kernel
theorem Packing.row_205 : Packing.checkRow 205 = true := by decide +kernel
theorem Packing.row_206 : Packing.checkRow 206 = true := by decide +kernel
theorem Packing.row_207 : Packing.checkRow 207 = true := by decide +kernel
theorem Packing.row_208 : Packing.checkRow 208 = true := by decide +kernel
theorem Packing.row_209 : Packing.checkRow 209 = true := by decide +kernel

theorem Packing.rows_34 (i : ℕ) (lo : 204 ≤ i) (hi : i < 210) :
    Packing.checkRow i = true := by
  have hcases : i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_204
  · exact Packing.row_205
  · exact Packing.row_206
  · exact Packing.row_207
  · exact Packing.row_208
  · exact Packing.row_209
