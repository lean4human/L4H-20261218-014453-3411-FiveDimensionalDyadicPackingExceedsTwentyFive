import GraphValidation

theorem Packing.exists_pointCode (digitProof : ∀ a j : ℕ, a < 6 → j < 3 →
    Packing.checkDigitBlock a j = true)
    {v : Packing.Point} (allowed : Packing.InDifference v) (positive : 0 < Packing.score v) :
    ∃ i < 300, Packing.pointCode i = Packing.score v := by
  obtain ⟨a,b,c,e,j,valid,agree⟩ := Packing.diff_score_catalog allowed
  exact Packing.checkDigitBlock_sound (digitProof a.val j.val a.isLt j.isLt)
    b.isLt c.isLt e.isLt (by exact_mod_cast valid) (Packing.score v) positive agree

theorem Packing.graphEdge (rowProof : ∀ i : ℕ, i < 300 → Packing.checkRow i = true)
    {i j : ℕ} (hi : i < 300) (hj : j < 300) (different : i ≠ j)
    (forward : Packing.checkDifference (Packing.pointCode i - Packing.pointCode j) = true)
    (reverse : Packing.checkDifference (Packing.pointCode j - Packing.pointCode i) = true) :
    (Packing.rows i).testBit j = true := by
  rcases lt_or_gt_of_ne different with h | h
  · exact (Packing.checkRow_sound (rowProof j hj) h reverse).2
  · exact (Packing.checkRow_sound (rowProof i hi) h forward).1

theorem Packing.card_at_most_twenty_five (rowProof : ∀ i : ℕ, i < 300 →
    Packing.checkRow i = true)
    (digitProof : ∀ a j : ℕ, a < 6 → j < 3 → Packing.checkDigitBlock a j = true)
    (cliqueBound : Packing.Bound Packing.rows 24 (2^300 - 1))
    (p : Finset Packing.Point) (nonempty : p.Nonempty)
    (totals : ∀ x ∈ p, ∑ i, x i = 0)
    (allowed : ∀ x ∈ p, ∀ y ∈ p, Packing.InDifference (x-y)) : p.card ≤ 25 := by
  classical
  obtain ⟨origin, originMem, minimum⟩ := Finset.exists_min_image p Packing.score nonempty
  let trimmed := p.erase origin
  have translated (x : Packing.Point) (hx : x ∈ trimmed) :
      ∃ i < 300, Packing.pointCode i = Packing.score (x-origin) := by
    obtain ⟨notOrigin, xMem⟩ := Finset.mem_erase.mp hx
    have weak := minimum x xMem
    have strict : Packing.score origin < Packing.score x := by
      by_contra! reversed
      apply notOrigin
      exact Packing.score_inj_on totals allowed xMem originMem (le_antisymm reversed weak)
    apply Packing.exists_pointCode digitProof (allowed x xMem origin originMem)
    rw [Packing.score_sub]
    exact sub_pos.mpr strict
  let index (x : Packing.Point) : ℕ :=
    if hx : x ∈ trimmed then Classical.choose (translated x hx) else 0
  have indexSpec (x : Packing.Point) (hx : x ∈ trimmed) :
      index x < 300 ∧ Packing.pointCode (index x) = Packing.score (x-origin) := by
    have chosen := Classical.choose_spec (translated x hx)
    simpa only [index, dite_eq_left hx] using chosen
  let points := trimmed.image index
  have injective : Set.InjOn index trimmed := by
    intro x hx y hy equal
    have hx' : x ∈ trimmed := hx
    have hy' : y ∈ trimmed := hy
    have scoreX := (indexSpec x hx').2
    have scoreY := (indexSpec y hy').2
    rw [equal, scoreY, Packing.score_sub, Packing.score_sub] at scoreX
    exact Packing.score_inj_on totals allowed (Finset.mem_erase.mp hx').2
      (Finset.mem_erase.mp hy').2 (by omega)
  have covered : Packing.Covered (2^300 - 1) points := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    simp [Nat.testBit_two_pow_sub_one, (indexSpec x hx).1]
  have clique : Packing.IsClique Packing.rows points := by
    intro i hi j hj distinct
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨inx,codeX⟩ := indexSpec x hx
    obtain ⟨iny,codeY⟩ := indexSpec y hy
    have hx' := (Finset.mem_erase.mp hx).2
    have hy' := (Finset.mem_erase.mp hy).2
    have difference (a b : Packing.Point) :
        Packing.score (a-origin) - Packing.score (b-origin) = Packing.score (a-b) := by
      simp only [Packing.score_sub]
      omega
    apply Packing.graphEdge rowProof inx iny distinct
    · rw [codeX, codeY, difference]
      exact Packing.checkDifference_complete (allowed x hx' y hy')
    · rw [codeX, codeY, difference]
      exact Packing.checkDifference_complete (allowed y hy' x hx')
  have h := cliqueBound points clique covered
  have unchanged : points.card = trimmed.card := Finset.card_image_of_injOn injective
  have erased : trimmed.card = p.card - 1 := Finset.card_erase_of_mem originMem
  omega
