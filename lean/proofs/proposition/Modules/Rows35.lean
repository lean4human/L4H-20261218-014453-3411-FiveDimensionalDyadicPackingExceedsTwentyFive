import GraphValidation

theorem Packing.row_210 : Packing.checkRow 210 = true := by decide +kernel
theorem Packing.row_211 : Packing.checkRow 211 = true := by decide +kernel
theorem Packing.row_212 : Packing.checkRow 212 = true := by decide +kernel
theorem Packing.row_213 : Packing.checkRow 213 = true := by decide +kernel
theorem Packing.row_214 : Packing.checkRow 214 = true := by decide +kernel
theorem Packing.row_215 : Packing.checkRow 215 = true := by decide +kernel

theorem Packing.rows_35 (i : ℕ) (lo : 210 ≤ i) (hi : i < 216) :
    Packing.checkRow i = true := by
  have hcases : i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_210
  · exact Packing.row_211
  · exact Packing.row_212
  · exact Packing.row_213
  · exact Packing.row_214
  · exact Packing.row_215
