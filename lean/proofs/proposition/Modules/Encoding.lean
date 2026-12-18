import Geometry

structure Packing.Coordinates where
  first : ℤ
  second : ℤ
  third : ℤ
  fourth : ℤ

def Packing.remainder (n : ℤ) : ℤ := (n + 32) % 64 - 32

def Packing.quotient (n : ℤ) : ℤ := (n + 32) / 64

def Packing.decode (n : ℤ) : Packing.Coordinates :=
  let q1 := Packing.quotient n
  let q2 := Packing.quotient q1
  let q3 := Packing.quotient q2
  ⟨q3, Packing.remainder q2, Packing.remainder q1, Packing.remainder n⟩

theorem Packing.decode_step (q d : ℤ) (lower : -16 ≤ d) (upper : d ≤ 16) :
    Packing.remainder (64*q+d) = d ∧ Packing.quotient (64*q+d) = q := by
  unfold Packing.remainder Packing.quotient
  omega

theorem Packing.decode_score (x : Packing.Point) (bounded : ∀ i, -16 ≤ x i ∧ x i ≤ 16) :
    Packing.decode (Packing.score x) = ⟨x 0, x 1, x 2, x 3⟩ := by
  have f0 := Packing.decode_step (4096*x 0+64*x 1+x 2) (x 3) (bounded 3).1 (bounded 3).2
  have f1 := Packing.decode_step (64*x 0+x 1) (x 2) (bounded 2).1 (bounded 2).2
  have f2 := Packing.decode_step (x 0) (x 1) (bounded 1).1 (bounded 1).2
  have agree : Packing.score x = 64*(4096*x 0+64*x 1+x 2)+x 3 := by
    unfold Packing.score
    ring
  simp only [Packing.decode]
  rw [agree, f0.1, f0.2]
  rw [show 4096*x 0+64*x 1+x 2 = 64*(64*x 0+x 1)+x 2 by ring, f1.1, f1.2, f2.1, f2.2]

theorem Packing.diffBound {x : Packing.Point} (allowed : Packing.InDifference x) :
    ∀ v, -16 ≤ x v ∧ x v ≤ 16 := by
  intro v
  obtain ⟨j,z,hj,zt,side,scale⟩ := allowed
  have zBound : -4 ≤ z v ∧ z v ≤ 4 := by
    rcases side with low | high
    · exact ⟨by have := low v; omega, Packing.oneSidedBound z zt low v⟩
    · have opposite := Packing.oneSidedBound (-z)
        (by simp [Finset.sum_neg_distrib,zt]) (fun i => by simpa using high i) v
      change -z v ≤ 4 at opposite
      exact ⟨by omega, by have := high v; omega⟩
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesJ with rfl | rfl | rfl <;> rw [scale v] <;> norm_num <;> omega

def Packing.checkScale (s : ℤ) (c : Packing.Coordinates) : Bool :=
  let fifth := -(c.first + c.second + c.third + c.fourth)
  decide ((c.first % s = 0 ∧ c.second % s = 0 ∧ c.third % s = 0 ∧
      c.fourth % s = 0 ∧ fifth % s = 0) ∧
      ((-s ≤ c.first ∧ -s ≤ c.second ∧ -s ≤ c.third ∧ -s ≤ c.fourth ∧ -s ≤ fifth) ∨
       (c.first ≤ s ∧ c.second ≤ s ∧ c.third ≤ s ∧ c.fourth ≤ s ∧ fifth ≤ s)))

def Packing.checkDifference (code : ℤ) : Bool :=
  let c := Packing.decode code
  Packing.checkScale 1 c || Packing.checkScale 2 c || Packing.checkScale 4 c

theorem Packing.checkDifference_complete {x : Packing.Point} (allowed : Packing.InDifference x) :
    Packing.checkDifference (Packing.score x) = true := by
  unfold Packing.checkDifference
  rw [Packing.decode_score x (Packing.diffBound allowed)]
  obtain ⟨j, z, hj, total, side, scale⟩ := allowed
  have fifth : -(x 0 + x 1 + x 2 + x 3) = x 4 := by
    have h : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := calc
      _ = ∑ i, x i := by simp [Fin.sum_univ_succ, add_assoc]
      _ = ∑ i, (2 : ℤ)^j * z i := Finset.sum_congr rfl (fun i _ => scale i)
      _ = 0 := by rw [← Finset.mul_sum,total,mul_zero]
    omega
  have yes : Packing.checkScale ((2 : ℤ)^j) ⟨x 0,x 1,x 2,x 3⟩ = true := by
    unfold Packing.checkScale
    simp only [decide_eq_true_eq]
    rw [fifth]
    have integral (i : Fin 5) : x i % (2 : ℤ)^j = 0 := by
      rw [scale i, Int.mul_emod_right]
    refine ⟨⟨integral 0, integral 1, integral 2, integral 3, integral 4⟩,?_⟩
    have positive : 0 ≤ (2 : ℤ)^j := by positivity
    rcases side with lower | upper
    · have lb (i : Fin 5) : -(2 : ℤ)^j ≤ x i := by
        rw [scale i, ← mul_neg_one]
        exact mul_le_mul_of_nonneg_left (lower i) positive
      exact Or.inl ⟨lb 0, lb 1, lb 2, lb 3, lb 4⟩
    · have ub (i : Fin 5) : x i ≤ (2 : ℤ)^j := by
        rw [scale i]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (upper i) positive
      exact Or.inr ⟨ub 0, ub 1, ub 2, ub 3, ub 4⟩
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesJ with rfl | rfl | rfl <;> norm_num at yes <;> simp [yes]
