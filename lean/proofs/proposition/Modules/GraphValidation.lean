import Encoding
import PointData

def Packing.pointCodes : Array ℤ :=
  List.toArray [983300, 1063940, 1065200, 1065220, 4177660, 15620, 16628, 999428, 16644, 48892, 999680, 999684,
    1047812, 1048820, 1048836, 1064192, 1064196, 1064948, 491650, 1064964, 3129084, 3129088, 1065204, 1065216,
    3129340, 245825, 1031932, 3145468, 1015556, 1031944, 1031684, 1016060, 1016068, 1032700, 7810, 531970,
    1032440, 1032452, 3905, 499714, 249857, 499840, 62, 248, 8314, 249920, 265985, 499842,
    532600, 260, 3968, 249921, 1064444, 1064696, 2080508, 65, 508, 3969, 8322, 15872,
    532610, 1064452, 1064708, 2080516, 127, 4094, 4157, 15876, 16376, 16388, 523906, 1081084,
    2081020, 4097, 24446, 253952, 266300, 1065208, 1065212, 2088830, 4158, 4161, 16632, 16640,
    32508, 253953, 261953, 124, 4160, 8127, 12223, 32512, 8128, 32764, 254016, 266305,
    524410, 2113276, 130, 7936, 8191, 532096, 1044415, 254, 7938, 262016, 524418, 532098,
    1015808, 8188, 253889, 262017, 262205, 266048, 1015812, 257921, 257983, 262142, 266049, 532474,
    8194, 16124, 1016064, 8316, 16132, 254015, 257986, 262145, 262209, 532482, 8320, 16254,
    262206, 266237, 515966, 532602, 1048064, 16256, 254017, 262208, 507778, 532608, 1048068, 1048568,
    16382, 258110, 507904, 515842, 515972, 1048580, 16636, 266112, 266241, 266301, 507906, 1564542,
    258113, 258175, 508030, 782271, 1048824, 1048832, 1564544, 266238, 266304, 508032, 782272, 1564670,
    266240, 508034, 782335, 1572734, 4031, 516220, 516350, 520128, 786367, 524032, 1064448, 1,
    4033, 516226, 520191, 524034, 1031936, 1031940, 1064952, 1064960, 2080512, 63, 266111, 266174,
    520192, 524284, 1032188, 64, 1032196, 2080764, 266113, 266177, 520127, 524223, 524290, 1032444,
    1032448, 2080768, 4032, 257984, 524224, 524412, 1048316, 4159, 257985, 520129, 524287, 524416,
    1048324, 4095, 258047, 532222, 532348, 2096892, 4096, 532224, 1040254, 2096896, 258049, 266302,
    266303, 520255, 532226, 532354, 2097148, 258111, 270271, 532476, 1040258, 1048828, 258112, 532480,
    1040256, 262079, 528319, 1040382, 1040510, 8062, 262081, 532604, 532606, 540542, 1040384, 1064700,
    1064704, 8066, 1064956, 258048, 1048446, 1048448, 1056638, 262207, 1048574, 262080, 266175, 8318,
    266176, 262143, 262144, 266239, 515968, 515970, 516094, 516098, 516222, 4, 516224, 2,
    252, 524158, 256, 126, 524162, 128, 16128, 8064, 524414, 16380, 16384, 532350,
    8190, 532352, 8192, 532478, 516096, 1032192, 524160, 1048320, 524286, 1048572, 524288, 1048576]

def Packing.pointCode (i : ℕ) : ℤ := Packing.pointCodes[i]?.getD 0

def Packing.checkRow (i : ℕ) : Bool :=
  (List.range i).all fun j =>
    (Packing.fastBit (Packing.rows i) j && Packing.fastBit (Packing.rows j) i) ||
      !Packing.checkDifference (Packing.pointCode i - Packing.pointCode j)

theorem Packing.checkRow_sound {i j : ℕ} (checked : Packing.checkRow i = true)
    (hj : j < i)
    (allows : Packing.checkDifference (Packing.pointCode i - Packing.pointCode j) = true) :
    (Packing.rows i).testBit j = true ∧ (Packing.rows j).testBit i = true := by
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  simpa only [allows, Bool.not_true, Bool.or_false, Bool.and_eq_true,
    Packing.fastBit_eq] using h

def Packing.checkDigit (a b c e j : ℕ) : Bool :=
  if a + b + c + e ≤ 5 then
    let code := (2 : ℤ)^j *
      (262144 * ((a : ℤ) - 1) + 4096 * ((b : ℤ) - 1) + 64 * ((c : ℤ) - 1) + ((e : ℤ) - 1))
    if code = 0 then true else
      Packing.pointCodes.contains (if 0 < code then code else -code)
  else true

def Packing.checkDigitBlock (a j : ℕ) : Bool :=
  (List.range 6).all fun b => (List.range 6).all fun c => (List.range 6).all fun e =>
    Packing.checkDigit a b c e j

theorem Packing.checkDigitBlock_sound {a j : ℕ} (checked : Packing.checkDigitBlock a j = true)
    {b c e : ℕ} (hb : b < 6) (hc : c < 6) (he : e < 6)
    (sum : a + b + c + e ≤ 5)
    (x : ℤ) (positive : 0 < x)
    (eq :
      let code := (2 : ℤ)^j *
        (262144 * ((a : ℤ) - 1) + 4096 * ((b : ℤ) - 1) + 64 * ((c : ℤ) - 1) + ((e : ℤ) - 1))
      x = code ∨ x = -code) :
    ∃ i < 300, Packing.pointCode i = x := by
  have bcheck := List.all_eq_true.mp checked b (List.mem_range.mpr hb)
  have ccheck := List.all_eq_true.mp bcheck c (List.mem_range.mpr hc)
  have echeck := List.all_eq_true.mp ccheck e (List.mem_range.mpr he)
  simp only [Packing.checkDigit, ite_eq_left sum] at echeck
  let code := (2 : ℤ)^j *
    (262144 * ((a : ℤ) - 1) + 4096 * ((b : ℤ) - 1) + 64 * ((c : ℤ) - 1) + ((e : ℤ) - 1))
  change x = code ∨ x = -code at eq
  change (if code = 0 then true else Packing.pointCodes.contains (if 0 < code then code else -code)) =
    true at echeck
  have nz : code ≠ 0 := by rcases eq with h | h <;> omega
  have posChoice : (if 0 < code then code else -code) = x := by
    split <;> rcases eq with h | h <;> omega
  rw [ite_eq_right nz, posChoice] at echeck
  obtain ⟨i, ih, value⟩ := Array.mem_iff_getElem.mp (Array.contains_iff_mem.mp echeck)
  have size : Packing.pointCodes.size = 300 := by decide +kernel
  refine ⟨i, by simpa only [size] using ih, ?_⟩
  unfold Packing.pointCode
  rw [getElem?_pos Packing.pointCodes i ih]
  exact value
