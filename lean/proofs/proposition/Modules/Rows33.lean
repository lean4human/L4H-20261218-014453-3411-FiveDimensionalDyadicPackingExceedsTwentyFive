import GraphValidation

theorem Packing.row_198 : Packing.checkRow 198 = true := by decide +kernel
theorem Packing.row_199 : Packing.checkRow 199 = true := by decide +kernel
theorem Packing.row_200 : Packing.checkRow 200 = true := by decide +kernel
theorem Packing.row_201 : Packing.checkRow 201 = true := by decide +kernel
theorem Packing.row_202 : Packing.checkRow 202 = true := by decide +kernel
theorem Packing.row_203 : Packing.checkRow 203 = true := by decide +kernel

theorem Packing.rows_33 (i : ℕ) (lo : 198 ≤ i) (hi : i < 204) :
    Packing.checkRow i = true := by
  have hcases : i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Packing.row_198
  · exact Packing.row_199
  · exact Packing.row_200
  · exact Packing.row_201
  · exact Packing.row_202
  · exact Packing.row_203
