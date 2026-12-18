import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

abbrev Packing.Point := Fin 5 → ℤ

def Packing.score (x : Packing.Point) : ℤ :=
  262144 * x 0 + 4096 * x 1 + 64 * x 2 + x 3

theorem Packing.score_sub (x y : Packing.Point) :
    Packing.score (x-y) = Packing.score x - Packing.score y := by
  simp only [Packing.score, Pi.sub_apply]
  ring

theorem Packing.score_zero (x : Packing.Point) (total : ∑ i, x i = 0)
    (bound : ∀ i, -16 ≤ x i ∧ x i ≤ 16) (zeroScore : Packing.score x = 0) : x = 0 := by
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  simp only [Packing.score] at zeroScore
  have z0 : x 0 = 0 := by omega
  have z1 : x 1 = 0 := by omega
  have z2 : x 2 = 0 := by omega
  have z3 : x 3 = 0 := by omega
  simp [Fin.sum_univ_succ, z0,z1,z2,z3] at total
  ext i
  fin_cases i <;> assumption

def Packing.InDifference (x : Packing.Point) : Prop :=
  ∃ (j : ℕ) (z : Packing.Point),
    j ≤ 2 ∧ (∑ i, z i = 0) ∧ ((∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1)) ∧
    ∀ i, x i = (2 : ℤ) ^ j * z i

theorem Packing.oneSidedBound (z : Packing.Point) (total : ∑ i, z i = 0)
    (oneSided : ∀ i, -1 ≤ z i) : ∀ i, z i ≤ 4 := by
  have h0 := oneSided 0
  have h1 := oneSided 1
  have h2 := oneSided 2
  have h3 := oneSided 3
  have h4 := oneSided 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at total
  norm_num at total
  intro i
  fin_cases i
  · change z 0 ≤ 4; omega
  · change z 1 ≤ 4; omega
  · change z 2 ≤ 4; omega
  · change z 3 ≤ 4; omega
  · change z 4 ≤ 4; omega

theorem Packing.diff_score_catalog {x : Packing.Point} (allowed : Packing.InDifference x) :
    ∃ (a b c e : Fin 6) (j : Fin 3),
      (a.val : ℤ) + b.val + c.val + e.val ≤ 5 ∧
      let val := (2 : ℤ)^j.val *
        (262144 * ((a.val : ℤ) - 1) + 4096 * ((b.val : ℤ) - 1) +
          64 * ((c.val : ℤ) - 1) + ((e.val : ℤ) - 1))
      Packing.score x = val ∨ Packing.score x = -val := by
  obtain ⟨j,z,hj,ztotal,side,scale⟩ := allowed
  have claim (w : Packing.Point) (wtotal : ∑ i, w i = 0) (low : ∀ i, -1 ≤ w i) :
      ∃ a b c e : Fin 6,
        (a.val : ℤ) + b.val + c.val + e.val ≤ 5 ∧
        (a.val : ℤ) - 1 = w 0 ∧ (b.val : ℤ) - 1 = w 1 ∧
        (c.val : ℤ) - 1 = w 2 ∧ (e.val : ℤ) - 1 = w 3 := by
    have high := Packing.oneSidedBound w wtotal low
    let digit (i : Fin 5) : Fin 6 := ⟨(w i + 1).toNat, by
      have := high i
      omega⟩
    have digitValue (i : Fin 5) : ((digit i).val : ℤ) - 1 = w i := by
      have := low i
      change (((w i + 1).toNat : ℕ) : ℤ) - 1 = w i
      omega
    refine ⟨digit 0,digit 1,digit 2,digit 3, ?_, digitValue 0, digitValue 1,
      digitValue 2,digitValue 3⟩
    have h0 := digitValue 0
    have h1 := digitValue 1
    have h2 := digitValue 2
    have h3 := digitValue 3
    have h4 := low 4
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at wtotal
    norm_num at wtotal
    omega
  rcases side with low | high
  · obtain ⟨a,b,c,e,hs,ha,hb,hc,he⟩ := claim z ztotal low
    refine ⟨a,b,c,e, ⟨j,by omega⟩,hs,Or.inl ?_⟩
    dsimp [Packing.score]
    rw [ha,hb,hc,he,scale 0,scale 1,scale 2,scale 3]
    ring
  · obtain ⟨a,b,c,e,hs,ha,hb,hc,he⟩ := claim (-z)
      (by simp [Finset.sum_neg_distrib,ztotal]) (fun i => by simpa using high i)
    refine ⟨a,b,c,e, ⟨j,by omega⟩,hs,Or.inr ?_⟩
    dsimp [Packing.score]
    rw [ha,hb,hc,he,scale 0,scale 1,scale 2,scale 3]
    simp only [Pi.neg_apply]
    ring

theorem Packing.score_inj_on {s : Finset Packing.Point}
    (totals : ∀ x ∈ s, ∑ i, x i = 0)
    (allowed : ∀ x ∈ s, ∀ y ∈ s, Packing.InDifference (x-y))
    {x y : Packing.Point} (hx : x ∈ s) (hy : y ∈ s) (eq : Packing.score x = Packing.score y) :
    x = y := by
  have diffTotal : ∑ i, (x-y) i = 0 := by
    simp [Finset.sum_sub_distrib, totals x hx, totals y hy]
  have diffBound (v : Fin 5) : -16 ≤ (x-y) v ∧ (x-y) v ≤ 16 := by
    obtain ⟨j,z,hj,zt,side,scale⟩ := allowed x hx y hy
    have zBound : -4 ≤ z v ∧ z v ≤ 4 := by
      rcases side with low | high
      · exact ⟨by have := low v; omega, Packing.oneSidedBound z zt low v⟩
      · have opposite := Packing.oneSidedBound (-z)
          (by simp [Finset.sum_neg_distrib,zt]) (fun i => by simpa using high i) v
        change -z v ≤ 4 at opposite
        exact ⟨by omega, by have := high v; omega⟩
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> rw [scale v] <;> norm_num <;> omega
  have h := Packing.score_zero (x-y) diffTotal diffBound (by rw [Packing.score_sub,eq,sub_self])
  exact sub_eq_zero.mp h
