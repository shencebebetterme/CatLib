/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/CupCap, Lemmas/TemperleyLieb/Interchange.
-/
module

public import CatLib.TemperleyLieb.Stack
public import CatLib.TemperleyLieb.Diagram

@[expose] public section

/-
A pairing with an arc joining two adjacent points of one side absorbs the cup–cap pairing placed
against that side: stacking closes one loop and gives the pairing back.
-/

namespace CatLib.TemperleyLieb

open Sum

/-- The hypotheses that `u` is the pairing of the cup–cap generator at positions `i`, `i + 1` of a
strip with `n` points on each side: bottom `i` and `i + 1` are joined, top `i` and `i + 1` are
joined, and every other bottom point is joined to the top point above it. -/
def IsCupCapAt {n : ℕ} (u : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < n, u (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩ ∧
    u (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩ ∧
    ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → u (inl k) = inr k

variable {l n : ℕ}

/-- If two colourings agree away from the two ends of one arc, the second gives one colour to
these two ends and the first is compatible with the pairing, then so is the second. -/
theorem compat_congr_of_arc {W C : Type*} {σ : W → W} (hinv : ∀ w, σ (σ w) = w) {y y' : W}
    (hy : σ y = y') {c c' : W → C} (hc' : c' y = c' y')
    (h : ∀ w, w ≠ y → w ≠ y' → c w = c' w) (H : Compat σ c) : Compat σ c' := by
  have hy' : σ y' = y := by rw [← hy, hinv]
  intro v
  by_cases h1 : v = y
  · rw [h1, hy, hc']
  · by_cases h2 : v = y'
    · rw [h2, hy', hc']
    · have h3 : σ v ≠ y := fun e => h2 (by rw [← hinv v, e, hy])
      have h4 : σ v ≠ y' := fun e => h1 (by rw [← hinv v, e, hy'])
      rw [← h _ h3 h4, ← h _ h1 h2]
      exact H v

/-- Compatibility of a colouring with a cup–cap pairing. -/
theorem compat_cupCap_iff {C : Type*} {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    {i : ℕ} (h : IsCupCapAt u i) (a z : Fin n → C) :
    Compat u (Sum.elim a z) ↔
      ∃ hi : i + 1 < n, a ⟨i, by omega⟩ = a ⟨i + 1, hi⟩ ∧ z ⟨i, by omega⟩ = z ⟨i + 1, hi⟩ ∧
        ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → a k = z k := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  have h1' : u (inl ⟨i + 1, hi⟩) = inl ⟨i, by omega⟩ := by rw [← h1, hu.1]
  have h2' : u (inr ⟨i + 1, hi⟩) = inr ⟨i, by omega⟩ := by rw [← h2, hu.1]
  have h3' : ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → u (inr k) = inl k := by
    intro k hk hk'
    rw [← h3 k hk hk', hu.1]
  constructor
  · intro hc
    refine ⟨hi, ?_, ?_, fun k hk hk' => ?_⟩
    · have := hc (inl ⟨i, by omega⟩)
      rw [h1] at this
      exact this.symm
    · have := hc (inr ⟨i, by omega⟩)
      rw [h2] at this
      exact this.symm
    · have := hc (inl k)
      rw [h3 k hk hk'] at this
      exact this.symm
  · rintro ⟨_, e1, e2, e3⟩ w
    rcases w with k | k
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, by omega⟩ := Fin.ext hk
        rw [this, h1]; exact e1.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, h1']; exact e1
        · rw [h3 k hk hk']; exact (e3 k hk hk').symm
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, by omega⟩ := Fin.ext hk
        rw [this, h2]; exact e2.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, h2']; exact e2
        · rw [h3' k hk hk']; exact e3 k hk hk'

/-- The colouring matrix of a pairing with a top arc at `i`, `i + 1` absorbs the cup–cap pairing
at `i` placed above it, at the price of the number of colours. -/
theorem colMatrix_mul_cupCap {C : Type*} [Fintype C] {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    colMatrix C w * colMatrix C u = Fintype.card C • colMatrix C w := by
  classical
  have hi : i + 1 < n := h.1
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [colMatrix]
  set I : Fin n := ⟨i, by omega⟩ with hI
  set J : Fin n := ⟨i + 1, hi⟩ with hJ
  have hIJ : I ≠ J := by
    intro e
    have := congrArg Fin.val e
    simp [hI, hJ] at this
  have hwI : w (inr I) = inr J := hwi hi
  by_cases hz : z I = z J
  · -- the middle colourings that contribute are `z` recoloured at `i`, `i + 1`
    let g : C → Fin n → C := fun c => Function.update (Function.update z I c) J c
    have hgI : ∀ c, g c I = c := fun c => by simp [g, hIJ]
    have hgJ : ∀ c, g c J = c := fun c => by simp [g]
    have hgk : ∀ c (k : Fin n), k ≠ I → k ≠ J → g c k = z k := fun c k h1 h2 => by
      simp [g, h1, h2]
    have hginj : Function.Injective g := fun c c' e => by
      have := congrFun e I
      rwa [hgI, hgI] at this
    have hu_g : ∀ c, wt u (Sum.elim (g c) z) = 1 := by
      intro c
      unfold wt
      rw [ite_eq_left]
      rw [compat_cupCap_iff hu h]
      refine ⟨hi, ?_, hz, fun k hk hk' => ?_⟩
      · exact (hgI c).trans (hgJ c).symm
      · exact hgk c k (fun e => hk (by rw [e])) (fun e => hk' (by rw [e]))
    have hw_g : ∀ c, wt w (Sum.elim x (g c)) = wt w (Sum.elim x z) := by
      intro c
      unfold wt
      have hiff : Compat w (Sum.elim x (g c)) ↔ Compat w (Sum.elim x z) := by
        constructor
        · refine compat_congr_of_arc hw.1 hwI ?_ ?_
          · simpa using hz
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
        · refine compat_congr_of_arc hw.1 hwI ?_ ?_
          · simp [hgI, hgJ]
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact (hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))).symm
      rw [show Compat w (Sum.elim x (g c)) = Compat w (Sum.elim x z) from propext hiff]
    have hzero : ∀ a : Fin n → C, a ∉ Finset.image g Finset.univ →
        wt w (Sum.elim x a) * wt u (Sum.elim a z) = 0 := by
      intro a ha
      have : ¬ Compat u (Sum.elim a z) := by
        intro hc
        obtain ⟨_, e1, e2, e3⟩ := (compat_cupCap_iff hu h a z).1 hc
        apply ha
        rw [Finset.mem_image]
        refine ⟨a I, Finset.mem_univ _, ?_⟩
        funext k
        by_cases h1 : k = I
        · rw [h1, hgI]
        · by_cases h2 : k = J
          · rw [h2, hgJ]; exact e1
          · rw [hgk _ k h1 h2]
            refine (e3 k (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))).symm
      unfold wt
      rw [ite_eq_right this, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))
      (fun a _ ha => hzero a ha), Finset.sum_image (fun c _ c' _ e => hginj e)]
    simp only [hu_g, hw_g, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have h0 : wt w (Sum.elim x z) = 0 := by
      unfold wt
      rw [ite_eq_right]
      intro hc
      have := hc (inr I)
      rw [hwI] at this
      exact hz this.symm
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ Compat u (Sum.elim a z) := by
      intro hc
      obtain ⟨_, e1, e2, e3⟩ := (compat_cupCap_iff hu h a z).1 hc
      exact hz e2
    unfold wt
    rw [ite_eq_right this, mul_zero]

/-- A pairing with a top arc at `i`, `i + 1` absorbs the cup–cap pairing at `i` stacked above it:
one closed loop appears and the pairing is unchanged. -/
theorem stack_cupCap {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    (stack w u).2 = 1 ∧ (stack w u).1 = w := by
  have h1 := colMatrix_mul (C := Bool) hw hu
  rw [colMatrix_mul_cupCap hw hu h hwi] at h1
  have h2 : (2 : ℕ) ^ 1 • colMatrix Bool w = 2 ^ (stack w u).2 • colMatrix Bool (stack w u).1 := by
    rw [pow_one]
    simpa using h1
  have := eq_of_pow_smul_colMatrix_eq hw (isPairing_stack hw hu) h2
  exact ⟨this.1.symm, this.2.symm⟩

/-- Flipping a pairing twice gives it back. -/
theorem flipPartner_flipPartner {m : ℕ} (f : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    flipPartner (flipPartner f) = f := by
  funext x
  simp [flipPartner]

/-- The flip of a cup–cap pairing is a cup–cap pairing. -/
theorem IsCupCapAt.flipPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i) : IsCupCapAt (flipPartner u) i := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨hi, ?_, ?_, fun k hk hk' => ?_⟩
  · simp [CatLib.TemperleyLieb.flipPartner, h2]
  · simp [CatLib.TemperleyLieb.flipPartner, h1]
  · have : u (inr k) = inl k := by rw [← h3 k hk hk', hu.1]
    simp [CatLib.TemperleyLieb.flipPartner, this]

/-- A pairing with a bottom arc at `i`, `i + 1` absorbs the cup–cap pairing at `i` stacked below
it: one closed loop appears and the pairing is unchanged. -/
theorem cupCap_stack {w : Fin n ⊕ Fin l → Fin n ⊕ Fin l}
    (hw : IsPairing w ∅) {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅) {i : ℕ}
    (h : IsCupCapAt u i)
    (hwi : ∀ hi : i + 1 < n, w (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩) :
    (stack u w).2 = 1 ∧ (stack u w).1 = w := by
  have hw' := isPairing_flipPartner hw
  have hu' := isPairing_flipPartner hu
  have key := stack_cupCap hw' hu' (h.flipPartner hu)
    (fun hi => by simp [CatLib.TemperleyLieb.flipPartner, hwi hi])
  have hf := stack_flipPartner hu hw
  rw [hf.1, hf.2] at key
  refine ⟨key.1, ?_⟩
  rw [← flipPartner_flipPartner (stack u w).1, key.2, flipPartner_flipPartner]

end CatLib.TemperleyLieb

section

/-!
# The interchange law for stacking and juxtaposition

Placing pairings side by side and then stacking is the same as stacking and then placing side by
side, and the closed loops add up. The proof compares colouring matrices: the matrix of a
juxtaposition is the product of the entries of the two halves.
-/

namespace CatLib.TemperleyLieb

open Sum

section

variable {m n m' n' : ℕ}

/-- Two pairings without fixed points placed side by side form a pairing without fixed points. -/
theorem isPairing_tensorPartner {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n'} (hf : IsPairing f ∅) (hg : IsPairing g ∅) :
    IsPairing (tensorPartner f g) ∅ := by
  obtain ⟨h1, h2⟩ := isPairing_sumMap hf hg
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply, tensorPartner_apply, h1]
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro e
    exact Set.notMem_empty _ ((h2 w).1 ((tensorEquiv m n m' n').injective e))

/-- The colouring matrix of a juxtaposition: each entry is the product of the entries of the two
halves at the restricted colourings. -/
theorem colMatrix_tensorPartner (C : Type*) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (X : Fin (m + m') → C) (Y : Fin (n + n') → C) :
    colMatrix C (tensorPartner f g) X Y =
      colMatrix C f (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) *
        colMatrix C g (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) := by
  classical
  unfold colMatrix wt
  have h : Compat (tensorPartner f g) (Sum.elim X Y) ↔
      Compat f (Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j))) ∧
      Compat g (Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j))) :=
    forall_tensorPartner_elim_iff f g X Y
  by_cases h1 : Compat f (Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)))
  · by_cases h2 : Compat g (Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)))
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h.2 ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 (h.1 hc).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 (h.1 hc).1), zero_mul]

end

/-- A sum over the colourings of `m + m'` points is a double sum over the colourings of the
first `m` and of the last `m'` points. -/
theorem sum_fin_add_pi {C : Type*} [Fintype C] {m m' : ℕ}
    (F : (Fin m → C) → (Fin m' → C) → ℕ) :
    (∑ Y : Fin (m + m') → C, F (fun i => Y (Fin.castAdd m' i)) (fun i => Y (Fin.natAdd m i))) =
      ∑ Y₁ : Fin m → C, ∑ Y₂ : Fin m' → C, F Y₁ Y₂ := by
  rw [← Fintype.sum_prod_type (f := fun p : (Fin m → C) × (Fin m' → C) => F p.1 p.2)]
  refine (Fintype.sum_equiv (Fin.appendEquiv m m') _ _ fun p => ?_).symm
  simp [Fin.appendEquiv]

section

variable {l m p l' m' p' : ℕ}

/-- **Interchange law.** Stacking two juxtapositions gives the juxtaposition of the two stacks,
and the numbers of closed loops add up. -/
theorem stack_tensorPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {a' : Fin l' ⊕ Fin m' → Fin l' ⊕ Fin m'} {b' : Fin m' ⊕ Fin p' → Fin m' ⊕ Fin p'}
    (ha : IsPairing a ∅) (hb : IsPairing b ∅) (ha' : IsPairing a' ∅) (hb' : IsPairing b' ∅) :
    (stack (tensorPartner a a') (tensorPartner b b')).2 = (stack a b).2 + (stack a' b').2 ∧
      (stack (tensorPartner a a') (tensorPartner b b')).1 =
        tensorPartner (stack a b).1 (stack a' b').1 := by
  have hab := isPairing_stack ha hb
  have hab' := isPairing_stack ha' hb'
  have hT := isPairing_tensorPartner ha ha'
  have hT' := isPairing_tensorPartner hb hb'
  have e1 := colMatrix_mul (C := Bool) hT hT'
  have e2 : colMatrix Bool (tensorPartner a a') * colMatrix Bool (tensorPartner b b') =
      2 ^ ((stack a b).2 + (stack a' b').2) •
        colMatrix Bool (tensorPartner (stack a b).1 (stack a' b').1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_tensorPartner]
    simp only [colMatrix_tensorPartner]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) ha hb)
      (fun i => X (Fin.castAdd l' i))) (fun j => Z (Fin.castAdd p' j))
    have k2 := congrFun (congrFun (colMatrix_mul (C := Bool) ha' hb')
      (fun i => X (Fin.natAdd l i))) (fun j => Z (Fin.natAdd p j))
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1 k2
    rw [sum_fin_add_pi (fun Y₁ Y₂ =>
      colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
        colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
        (colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j)) *
          colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))))]
    have : ∀ (Y₁ : Fin m → Bool) (Y₂ : Fin m' → Bool),
        colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
          colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
          (colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j)) *
            colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))) =
        (colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
          colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j))) *
        (colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
          colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))) := by
      intro Y₁ Y₂; ring
    simp only [this]
    rw [← Finset.sum_mul_sum, k1, k2]
    simp only [smul_eq_mul]
    ring
  rw [e1, Fintype.card_bool] at e2
  exact eq_of_pow_smul_colMatrix_eq (isPairing_stack hT hT') (isPairing_tensorPartner hab hab') e2

/-- Identity strands side by side are identity strands. -/
theorem tensorPartner_idPartner (a b : ℕ) :
    tensorPartner (idPartner a) (idPartner b) = idPartner (a + b) := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv a a b b).surjective w
  rw [tensorPartner_apply]
  rcases w with (i | i) | (i | i) <;> rfl

end

end CatLib.TemperleyLieb

end

section

/-!
# Associativity of juxtaposition of pairings

`tensorPartner (tensorPartner f g) h` and `tensorPartner f (tensorPartner g h)` are the same
pairing once `Fin (m + m' + m'')` is identified with `Fin (m + (m' + m''))`.
-/

namespace CatLib.TemperleyLieb

open Sum

variable {m n m' n' m'' n'' : ℕ}

/-- The identification of the boundary points of three strips side by side, bracketed to the
left, with those bracketed to the right. -/
def assocCast (m n m' n' m'' n'' : ℕ) :
    Fin (m + m' + m'') ⊕ Fin (n + n' + n'') → Fin (m + (m' + m'')) ⊕ Fin (n + (n' + n'')) :=
  Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n''))

/-- The associativity cast keeps the ends of the first diagram in the first place. -/
theorem assocCast_left (u : Fin m ⊕ Fin n) :
    assocCast m n m' n' m'' n''
      (tensorEquiv (m + m') (n + n') m'' n'' (inl (tensorEquiv m n m' n' (inl u)))) =
    tensorEquiv m n (m' + m'') (n' + n'') (inl u) := by
  rcases u with i | j
  · simp only [tensorEquiv_inl_inl, assocCast, Sum.map_inl]
    congr 1
  · simp only [tensorEquiv_inl_inr, assocCast, Sum.map_inr]
    congr 1

/-- The associativity cast keeps the ends of the second diagram in the middle. -/
theorem assocCast_mid (v : Fin m' ⊕ Fin n') :
    assocCast m n m' n' m'' n''
      (tensorEquiv (m + m') (n + n') m'' n'' (inl (tensorEquiv m n m' n' (inr v)))) =
    tensorEquiv m n (m' + m'') (n' + n'')
      (inr (tensorEquiv m' n' m'' n'' (inl v))) := by
  rcases v with i | j
  · simp only [tensorEquiv_inl_inl, tensorEquiv_inr_inl, assocCast, Sum.map_inl]
    congr 1
  · simp only [tensorEquiv_inl_inr, tensorEquiv_inr_inr, assocCast, Sum.map_inr]
    congr 1

/-- The associativity cast keeps the ends of the third diagram in the last place. -/
theorem assocCast_right (t : Fin m'' ⊕ Fin n'') :
    assocCast m n m' n' m'' n'' (tensorEquiv (m + m') (n + n') m'' n'' (inr t)) =
    tensorEquiv m n (m' + m'') (n' + n'')
      (inr (tensorEquiv m' n' m'' n'' (inr t))) := by
  rcases t with i | j
  · simp only [tensorEquiv_inr_inl, assocCast, Sum.map_inl]
    congr 1
    ext
    simp [Nat.add_assoc]
  · simp only [tensorEquiv_inr_inr, assocCast, Sum.map_inr]
    congr 1
    ext
    simp [Nat.add_assoc]

/-- **Juxtaposition is associative**: the identification of the two bracketings carries the
left-bracketed pairing to the right-bracketed one. -/
theorem assocCast_tensorPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (h : Fin m'' ⊕ Fin n'' → Fin m'' ⊕ Fin n'')
    (w : Fin (m + m' + m'') ⊕ Fin (n + n' + n'')) :
    assocCast m n m' n' m'' n'' (tensorPartner (tensorPartner f g) h w) =
      tensorPartner f (tensorPartner g h) (assocCast m n m' n' m'' n'' w) := by
  obtain ⟨w, rfl⟩ := (tensorEquiv (m + m') (n + n') m'' n'').surjective w
  rcases w with w | t
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rcases w with u | v
    · rw [tensorPartner_apply, Sum.map_inl, tensorPartner_apply, Sum.map_inl, assocCast_left,
        assocCast_left, tensorPartner_apply, Sum.map_inl]
    · rw [tensorPartner_apply, Sum.map_inl, tensorPartner_apply, Sum.map_inr, assocCast_mid,
        assocCast_mid, tensorPartner_apply, Sum.map_inr, tensorPartner_apply, Sum.map_inl]
  · rw [tensorPartner_apply, Sum.map_inr, assocCast_right, assocCast_right, tensorPartner_apply,
      Sum.map_inr, tensorPartner_apply, Sum.map_inr]

end CatLib.TemperleyLieb

end
