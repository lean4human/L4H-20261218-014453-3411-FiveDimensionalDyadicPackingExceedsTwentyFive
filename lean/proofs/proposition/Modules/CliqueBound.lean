import Mathlib.Data.Finset.Card

def Packing.Mask.sub (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem Packing.Mask.sub_spec (a b i : ℕ) :
    (Packing.Mask.sub a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = false := by
  simp only [Packing.Mask.sub, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def Packing.IsClique (adj : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (adj x).testBit y = true

def Packing.Covered (p : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, p.testBit x = true
