import CliqueBound

def Packing.maskOf : List ℕ → ℕ
  | [] => 0
  | i :: is => (2 ^ i) ||| Packing.maskOf is

theorem Packing.maskOf_spec (is : List ℕ) (j : ℕ) :
    (Packing.maskOf is).testBit j = true ↔ j ∈ is := by
  induction is with
  | nil => simp [Packing.maskOf]
  | cons i is ih =>
    simp only [Packing.maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def Packing.fastBit (m i : ℕ) : Bool := decide (m / 2^i % 2 = 1)

theorem Packing.fastBit_eq (m i : ℕ) : Packing.fastBit m i = m.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

def Packing.isIndependent (adj : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | i :: is => is.all (fun j => !Packing.fastBit (adj i) j) && Packing.isIndependent adj is

theorem Packing.independent_bound (adj : ℕ → ℕ) (is : List ℕ) (s : Finset ℕ)
    (ok : Packing.isIndependent adj is = true)
    (clique : Packing.IsClique adj s) (members : ∀ j ∈ s, j ∈ is) :
    s.card ≤ 1 := by
  induction is with
  | nil =>
    apply Finset.card_le_one.mpr
    intro x hx
    exact (List.not_mem_nil (members x hx)).elim
  | cons i is ih =>
    simp only [Packing.isIndependent, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', Packing.fastBit_eq] at ok
    by_cases hi : i ∈ s
    · have same (j : ℕ) (hj : j ∈ s) : j = i := by
        rcases List.mem_cons.mp (members j hj) with eq | mem
        · exact eq
        by_contra ne
        have h := (ok.1 j mem).symm.trans (clique i hi j hj (Ne.symm ne))
        contradiction
      exact Finset.card_le_one.mpr (fun x hx y hy => (same x hx).trans (same y hy).symm)
    · apply ih ok.2
      intro j hj
      exact (List.mem_cons.mp (members j hj)).resolve_left (fun h => hi (h ▸ hj))

theorem Packing.covering_card (adj : ℕ → ℕ) (colors : List (List ℕ)) (s : Finset ℕ)
    (ok : colors.all (Packing.isIndependent adj) = true)
    (clique : Packing.IsClique adj s)
    (cover : ∀ j ∈ s, j ∈ colors.flatten) : s.card ≤ colors.length := by
  induction colors generalizing s with
  | nil =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      simpa using cover x hx)
    simp [he]
  | cons color colors ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    let inside := s.filter fun i => i ∈ color
    let outside := s.filter fun i => ¬ i ∈ color
    have hinside : inside.card ≤ 1 := by
      apply Packing.independent_bound adj color inside ok.1
      · intro x hx y hy ne
        exact clique x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
      · exact fun i hi => (Finset.mem_filter.mp hi).2
    have houtside : outside.card ≤ colors.length := by
      apply ih outside ok.2
      · intro x hx y hy ne
        exact clique x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
      · intro j hj
        obtain ⟨hj, hnc⟩ := Finset.mem_filter.mp hj
        exact (List.mem_append.mp (cover j hj)).resolve_left hnc
    have hsum : inside.card + outside.card = s.card :=
      Finset.card_filter_add_card_filter_not (s := s) (· ∈ color)
    simp only [List.length_cons]
    omega

def Packing.Bound (adj : ℕ → ℕ) (k p : ℕ) : Prop :=
  ∀ s : Finset ℕ, Packing.IsClique adj s → Packing.Covered p s → s.card ≤ k

theorem Packing.bound_of_colors (adj : ℕ → ℕ) (k p : ℕ) (colors : List (List ℕ))
    (count : colors.length ≤ k) (ok : colors.all (Packing.isIndependent adj) = true)
    (sub : p &&& Packing.maskOf colors.flatten = p) : Packing.Bound adj k p := by
  intro s clique covered
  apply (Packing.covering_card adj colors s ok clique ?_).trans count
  intro j hj
  have h := congrArg (fun n : ℕ => n.testBit j) sub
  rw [Nat.testBit_and, covered j hj, Bool.true_and] at h
  exact (Packing.maskOf_spec _ _).mp h

theorem Packing.bound_split (adj : ℕ → ℕ) (k p i rest near : ℕ)
    (hrest : Packing.Mask.sub p (2 ^ i) = rest)
    (hnear : rest &&& adj i = near)
    (skipVertex : Packing.Bound adj (k+1) rest)
    (keep : Packing.Bound adj k near) :
    Packing.Bound adj (k+1) p := by
  intro s clique cover
  have restCover (x : ℕ) (hx : x ∈ s) (ne : x ≠ i) : rest.testBit x = true := by
    rw [← hrest]
    apply (Packing.Mask.sub_spec _ _ _).mpr
    simp [cover x hx, Ne.symm ne]
  by_cases mem : i ∈ s
  · let remaining := s.erase i
    have remainingClique : Packing.IsClique adj remaining := by
      intro x hx y hy ne
      exact clique x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 ne
    have smaller : remaining.card ≤ k := by
      apply keep remaining remainingClique
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      simp only [← hnear, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨restCover x hx ne, clique i mem x hx ne.symm⟩
    have counts : remaining.card = s.card - 1 := Finset.card_erase_of_mem mem
    omega
  · exact skipVertex s clique (fun x hx => restCover x hx (fun h => mem (h ▸ hx)))
