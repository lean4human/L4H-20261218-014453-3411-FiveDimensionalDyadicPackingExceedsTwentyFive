import GraphValidation
import Mathlib.Tactic.IntervalCases

theorem Packing.digit_0_0 : Packing.checkDigitBlock 0 0 = true := by decide +kernel
theorem Packing.digit_0_1 : Packing.checkDigitBlock 0 1 = true := by decide +kernel
theorem Packing.digit_0_2 : Packing.checkDigitBlock 0 2 = true := by decide +kernel
theorem Packing.digit_1_0 : Packing.checkDigitBlock 1 0 = true := by decide +kernel
theorem Packing.digit_1_1 : Packing.checkDigitBlock 1 1 = true := by decide +kernel
theorem Packing.digit_1_2 : Packing.checkDigitBlock 1 2 = true := by decide +kernel
theorem Packing.digit_2_0 : Packing.checkDigitBlock 2 0 = true := by decide +kernel
theorem Packing.digit_2_1 : Packing.checkDigitBlock 2 1 = true := by decide +kernel
theorem Packing.digit_2_2 : Packing.checkDigitBlock 2 2 = true := by decide +kernel
theorem Packing.digit_3_0 : Packing.checkDigitBlock 3 0 = true := by decide +kernel
theorem Packing.digit_3_1 : Packing.checkDigitBlock 3 1 = true := by decide +kernel
theorem Packing.digit_3_2 : Packing.checkDigitBlock 3 2 = true := by decide +kernel
theorem Packing.digit_4_0 : Packing.checkDigitBlock 4 0 = true := by decide +kernel
theorem Packing.digit_4_1 : Packing.checkDigitBlock 4 1 = true := by decide +kernel
theorem Packing.digit_4_2 : Packing.checkDigitBlock 4 2 = true := by decide +kernel
theorem Packing.digit_5_0 : Packing.checkDigitBlock 5 0 = true := by decide +kernel
theorem Packing.digit_5_1 : Packing.checkDigitBlock 5 1 = true := by decide +kernel
theorem Packing.digit_5_2 : Packing.checkDigitBlock 5 2 = true := by decide +kernel

theorem Packing.allDigitsChecked (a j : ℕ) (ha : a < 6) (hj : j < 3) :
    Packing.checkDigitBlock a j = true := by
  interval_cases a <;> interval_cases j
  · exact Packing.digit_0_0
  · exact Packing.digit_0_1
  · exact Packing.digit_0_2
  · exact Packing.digit_1_0
  · exact Packing.digit_1_1
  · exact Packing.digit_1_2
  · exact Packing.digit_2_0
  · exact Packing.digit_2_1
  · exact Packing.digit_2_2
  · exact Packing.digit_3_0
  · exact Packing.digit_3_1
  · exact Packing.digit_3_2
  · exact Packing.digit_4_0
  · exact Packing.digit_4_1
  · exact Packing.digit_4_2
  · exact Packing.digit_5_0
  · exact Packing.digit_5_1
  · exact Packing.digit_5_2
