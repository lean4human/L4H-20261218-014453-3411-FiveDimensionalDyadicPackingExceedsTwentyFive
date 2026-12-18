import GraphValidation

theorem Packing.row_216 : Packing.checkRow 216 = true := by decide +kernel
theorem Packing.row_217 : Packing.checkRow 217 = true := by decide +kernel
theorem Packing.row_218 : Packing.checkRow 218 = true := by decide +kernel
theorem Packing.row_219 : Packing.checkRow 219 = true := by decide +kernel
theorem Packing.row_220 : Packing.checkRow 220 = true := by decide +kernel
theorem Packing.row_221 : Packing.checkRow 221 = true := by decide +kernel

theorem Packing.rows_36 (i : ℕ) (lo : 216 ≤ i) (hi : i < 222) :
    Packing.checkRow i = true := by
  have hcases : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_216
  · exact Packing.row_217
  · exact Packing.row_218
  · exact Packing.row_219
  · exact Packing.row_220
  · exact Packing.row_221
