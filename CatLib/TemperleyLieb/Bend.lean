/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TemperleyLieb/Bend, Lemmas/TemperleyLieb/BendStack.
-/
module

public import CatLib.TemperleyLieb.Category
public import CatLib.TemperleyLieb.CupCap
public import CatLib.TemperleyLieb.Standard
public import CatLib.TemperleyLieb.Generation

@[expose] public section

/-!
# Bending a strand of a Temperley–Lieb diagram

Stacking a diagram with `l + 1` bottom points, with one more strand on its right, on top of
`l` strands followed by a cup moves the last bottom point of the diagram to the top: no loop is
closed, and the result is the same pairing read on a strip with `l` bottom points. The proof
compares colourings.

* `stack_eq_of_compat`: a criterion for a stack to be a given pairing with no closed loop;
* `stack_bend`: the stack described above is `bendPartner f` (of
  `CatLib.TemperleyLieb.Standard`);
* `stack_bendPartner_cupCapPartner`: the snake identity, for the last generator with its last
  strand bent up;
* `compose_tensorLin_cup_injective`: the corresponding linear map on combinations of diagrams
  is injective;
* `exists_ne_zero_of_closed`: a family of sets of combinations of diagrams that is closed under
  composition and under adding a strand on the right, and has a nonzero member, has a nonzero
  member without bottom points.
-/

namespace CatLib.TemperleyLieb

open Sum

section criterion

variable {l m p : ℕ}

/-- A criterion for stacking: if the colourings of the outer points compatible with a pairing
`g` without fixed points are exactly those that extend to the middle points compatibly with `σ`
and `τ`, and the extension is unique, then `τ` stacked on `σ` is `g`, with no closed loop. -/
theorem stack_eq_of_compat {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {g : Fin l ⊕ Fin p → Fin l ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (hg : IsPairing g ∅)
    (h₁ : ∀ (X : Fin l → Bool) (Y : Fin m → Bool) (Z : Fin p → Bool),
      Compat σ (Sum.elim X Y) → Compat τ (Sum.elim Y Z) → Compat g (Sum.elim X Z))
    (h₂ : ∀ (X : Fin l → Bool) (Z : Fin p → Bool), Compat g (Sum.elim X Z) →
      ∃ Y : Fin m → Bool, Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z))
    (h₃ : ∀ (X : Fin l → Bool) (Y Y' : Fin m → Bool) (Z : Fin p → Bool),
      Compat σ (Sum.elim X Y) → Compat τ (Sum.elim Y Z) →
      Compat σ (Sum.elim X Y') → Compat τ (Sum.elim Y' Z) → Y = Y') :
    stack σ τ = (g, 0) := by
  classical
  have e1 := colMatrix_mul (C := Bool) hσ hτ
  have e2 : colMatrix Bool σ * colMatrix Bool τ = 2 ^ 0 • colMatrix Bool g := by
    ext X Z
    rw [Matrix.mul_apply, pow_zero, one_smul]
    unfold colMatrix wt
    by_cases hc : Compat g (Sum.elim X Z)
    · obtain ⟨Y, hY1, hY2⟩ := h₂ X Z hc
      rw [ite_eq_left hc, Finset.sum_eq_single Y]
      · rw [ite_eq_left hY1, ite_eq_left hY2]
      · intro Y' _ hne
        by_cases h1 : Compat σ (Sum.elim X Y')
        · by_cases h2 : Compat τ (Sum.elim Y' Z)
          · exact absurd (h₃ X Y' Y Z h1 h2 hY1 hY2) hne
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ Y) h
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun Y _ => ?_
      by_cases h1 : Compat σ (Sum.elim X Y)
      · rw [ite_eq_right (fun h2 => hc (h₁ X Y Z h1 h2)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h0, hg'⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hσ hτ) hg e2
  exact Prod.ext hg' h0

end criterion

section cup

/-- The pairing of the cup: no bottom point, and two top points joined to each other. -/
def cupPartner : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 2 :=
  Sum.map id Fin.rev

/-- The cup is a crossingless pairing. -/
theorem isDiagram_cupPartner : IsDiagram cupPartner := by
  decide

/-- The cup diagram: no bottom point, and two top points joined to each other. -/
def Diagram.cup : Diagram 0 2 :=
  ⟨cupPartner, isDiagram_cupPartner⟩

/-- A colouring is compatible with the cup when the two top points have one colour. -/
theorem compat_cupPartner_iff {C : Type*} (c : Fin 0 → C) (c' : Fin 2 → C) :
    Compat cupPartner (Sum.elim c c') ↔ c' 0 = c' 1 := by
  constructor
  · intro h
    exact h (inr 1)
  · rintro h (i | i)
    · exact i.elim0
    · fin_cases i
      · exact h.symm
      · exact h

end cup

section bend

variable {l n : ℕ}

/-- A colouring is compatible with the bent pairing exactly when the colouring read on the
original strip is compatible with the original pairing. -/
theorem compat_bendPartner_iff {C : Type*} (f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n)
    (X : Fin l → C) (Z : Fin (n + 1) → C) :
    Compat (bendPartner f) (Sum.elim X Z) ↔
      Compat f (Sum.elim (Fin.snoc X (Z (Fin.last n))) fun j => Z j.castSucc) := by
  have key : ∀ w, Sum.elim X Z (bendEquiv l n w) =
      Sum.elim (Fin.snoc (α := fun _ => C) X (Z (Fin.last n))) (fun j => Z j.castSucc) w := by
    rintro (i | j)
    · induction i using Fin.lastCases with
      | last => rw [bendEquiv_inl_last]; simp
      | cast i => rw [bendEquiv_inl_castSucc]; simp
    · rw [bendEquiv_inr]; simp
  unfold Compat
  constructor
  · intro h w
    rw [← key, ← key]
    simpa [bendPartner] using h (bendEquiv l n w)
  · intro h w
    have := h ((bendEquiv l n).symm w)
    rw [← key, ← key] at this
    simpa [bendPartner] using this

/-- A colouring is compatible with `l` strands followed by a cup when the bottom points have the
colours of the top points above them and the two ends of the cup have one colour. -/
theorem compat_idPartner_tensor_cupPartner_iff {C : Type*} (X : Fin l → C)
    (Y : Fin (l + 2) → C) :
    Compat (tensorPartner (idPartner l) cupPartner) (Sum.elim X Y) ↔
      (∀ i : Fin l, X i = Y i.castSucc.castSucc) ∧
        Y (Fin.last l).castSucc = Y (Fin.last (l + 1)) := by
  unfold Compat
  rw [forall_tensorPartner_elim_iff (idPartner l) cupPartner X Y, forall_idPartner_iff]
  have h := compat_cupPartner_iff (fun i => X (Fin.natAdd l i)) (fun j => Y (Fin.natAdd l j))
  unfold Compat at h
  rw [h]
  exact Iff.rfl

/-- A colouring is compatible with a pairing followed by one strand when its restriction is
compatible with the pairing and the last bottom and top points have one colour. -/
theorem compat_tensor_idPartner_one_iff {C : Type*}
    (f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n) (Y : Fin (l + 2) → C) (Z : Fin (n + 1) → C) :
    Compat (tensorPartner (m := l + 1) (m' := 1) f (idPartner 1)) (Sum.elim Y Z) ↔
      Compat f (Sum.elim (fun i => Y i.castSucc) fun j => Z j.castSucc) ∧
        Y (Fin.last (l + 1)) = Z (Fin.last n) := by
  unfold Compat
  rw [forall_tensorPartner_elim_iff f (idPartner 1) Y Z, forall_idPartner_iff]
  refine and_congr Iff.rfl ⟨fun h => h 0, fun h i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h

/-- **Bending.** Stacking a pairing with `l + 1` bottom points, with one more strand on its
right, on top of `l` strands followed by a cup closes no loop, and gives the pairing with its
last bottom strand bent up to the top. -/
theorem stack_bend {f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n} (hf : IsPairing f ∅) :
    stack (l := l) (m := l + 2) (p := n + 1) (tensorPartner (idPartner l) cupPartner)
      (tensorPartner (m := l + 1) (m' := 1) f (idPartner 1)) = (bendPartner f, 0) := by
  have hcup : IsPairing cupPartner ∅ :=
    ⟨isDiagram_cupPartner.1, fun w => by simpa using isDiagram_cupPartner.2.1 w⟩
  -- a compatible colouring of the middle points is determined by the outer colours
  have hY : ∀ (X : Fin l → Bool) (Y : Fin (l + 2) → Bool) (Z : Fin (n + 1) → Bool),
      ((∀ i : Fin l, X i = Y i.castSucc.castSucc) ∧
        Y (Fin.last l).castSucc = Y (Fin.last (l + 1))) →
      Y (Fin.last (l + 1)) = Z (Fin.last n) →
      Y = Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (Z (Fin.last n)))
        (Z (Fin.last n)) := by
    intro X Y Z h1 h2
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, h2]
    | cast j =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, h1.2, h2]
      | cast j => rw [Fin.snoc_castSucc, h1.1]
  have hbend : IsPairing (bendPartner f) ∅ := by
    refine ⟨fun w => ?_, fun w => ?_⟩
    · simp [bendPartner, hf.1]
    · simp only [bendPartner, Set.mem_empty_iff_false, iff_false]
      intro h
      have h' : f ((bendEquiv l n).symm w) = (bendEquiv l n).symm w := by
        rw [Equiv.eq_symm_apply]
        exact h
      exact Set.notMem_empty _ ((hf.2 _).1 h')
  refine stack_eq_of_compat (isPairing_tensorPartner (isPairing_idPartner l) hcup)
    (isPairing_tensorPartner hf (isPairing_idPartner 1)) hbend ?_ ?_ ?_
  · intro X Y Z h1 h2
    rw [compat_idPartner_tensor_cupPartner_iff] at h1
    rw [compat_tensor_idPartner_one_iff] at h2
    rw [compat_bendPartner_iff]
    have e := hY X Y Z h1 h2.2
    have h3 := h2.1
    rw [e] at h3
    simpa using h3
  · intro X Z h
    rw [compat_bendPartner_iff] at h
    refine ⟨Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (Z (Fin.last n)))
      (Z (Fin.last n)), ?_, ?_⟩
    · rw [compat_idPartner_tensor_cupPartner_iff]
      simp
    · rw [compat_tensor_idPartner_one_iff]
      simpa using h
  · intro X Y Y' Z h1 h2 h1' h2'
    rw [compat_idPartner_tensor_cupPartner_iff] at h1 h1'
    rw [compat_tensor_idPartner_one_iff] at h2 h2'
    rw [hY X Y Z h1 h2.2, hY X Y' Z h1' h2'.2]

end bend

section snake

variable {s : ℕ}

/-- A colouring is compatible with the last generator on `s + 2` strands, with its last bottom
strand bent up, when the last bottom point and the last top point have one colour, the two top
points before the last have one colour, and every other bottom point has the colour of the top
point above it. -/
theorem compat_bendPartner_cupCapPartner_iff {C : Type*} (X : Fin (s + 1) → C)
    (Y : Fin (s + 3) → C) :
    Compat (bendPartner (cupCapPartner s (Nat.lt_succ_self (s + 1)))) (Sum.elim X Y) ↔
      X (Fin.last s) = Y (Fin.last (s + 2)) ∧
        Y (Fin.last s).castSucc.castSucc = Y (Fin.last (s + 1)).castSucc ∧
        ∀ k : Fin s, X k.castSucc = Y k.castSucc.castSucc.castSucc := by
  rw [compat_bendPartner_iff, compat_cupCap_iff (isPairing_cupCapPartner s _)
    (isCupCapAt_cupCapPartner s _)]
  have a1 : ∀ h : s < s + 2, (⟨s, h⟩ : Fin (s + 2)) = (Fin.last s).castSucc := fun _ => rfl
  have a2 : ∀ h : s + 1 < s + 2, (⟨s + 1, h⟩ : Fin (s + 2)) = Fin.last (s + 1) := fun _ => rfl
  constructor
  · rintro ⟨hi, e1, e2, e3⟩
    rw [a1, a2, Fin.snoc_castSucc, Fin.snoc_last] at e1
    rw [a1, a2] at e2
    refine ⟨e1, e2, fun k => ?_⟩
    have h := e3 k.castSucc.castSucc (by simp; omega) (by simp; omega)
    rw [Fin.snoc_castSucc] at h
    exact h
  · rintro ⟨e1, e2, e3⟩
    refine ⟨Nat.lt_succ_self (s + 1), ?_, ?_, fun k hk hk' => ?_⟩
    · rw [a1, a2, Fin.snoc_castSucc, Fin.snoc_last]
      exact e1
    · rw [a1, a2]
      exact e2
    · have hk'' : (k : ℕ) < s := by omega
      have e : k = (⟨k, hk''⟩ : Fin s).castSucc.castSucc := Fin.ext rfl
      rw [e, Fin.snoc_castSucc]
      exact e3 ⟨k, hk''⟩

/-- A colouring is compatible with the reflection of the identity on `s + 2` strands with its
last strand bent up when every top point has the colour of the bottom point below it and the
last two bottom points have one colour. -/
theorem compat_flipPartner_bendPartner_idPartner_iff {C : Type*} (Y : Fin (s + 3) → C)
    (Z : Fin (s + 1) → C) :
    Compat (flipPartner (bendPartner (idPartner (s + 2)))) (Sum.elim Y Z) ↔
      (∀ i : Fin (s + 1), Z i = Y i.castSucc.castSucc) ∧
        Y (Fin.last (s + 2)) = Y (Fin.last (s + 1)).castSucc := by
  have key : ∀ v : Fin (s + 1) ⊕ Fin (s + 3), Sum.elim Y Z (Sum.swap v) = Sum.elim Z Y v := by
    rintro (v | v) <;> rfl
  have h1 : Compat (flipPartner (bendPartner (idPartner (s + 2)))) (Sum.elim Y Z) ↔
      Compat (bendPartner (idPartner (s + 2))) (Sum.elim Z Y) := by
    unfold Compat
    rw [forall_flipPartner_iff]
    exact forall_congr' fun w => by rw [key, key]
  rw [h1, compat_bendPartner_iff]
  unfold Compat
  rw [forall_idPartner_iff, Fin.forall_fin_succ']
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Snake identity.** The last generator on `s + 2` strands with its last bottom strand bent
up, closed on top by the reflection of the identity with its last strand bent up, is the
identity on `s + 1` strands, and no loop is closed. -/
theorem stack_bendPartner_cupCapPartner (s : ℕ) :
    stack (bendPartner (cupCapPartner s (Nat.lt_succ_self (s + 1))))
      (flipPartner (bendPartner (idPartner (s + 2)))) = (idPartner (s + 1), 0) := by
  -- a compatible colouring of the middle points is determined by the bottom colours
  have hY : ∀ (X : Fin (s + 1) → Bool) (Y : Fin (s + 3) → Bool),
      (X (Fin.last s) = Y (Fin.last (s + 2)) ∧
        Y (Fin.last s).castSucc.castSucc = Y (Fin.last (s + 1)).castSucc ∧
        ∀ k : Fin s, X k.castSucc = Y k.castSucc.castSucc.castSucc) →
      Y (Fin.last (s + 2)) = Y (Fin.last (s + 1)).castSucc →
      Y = Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (X (Fin.last s)))
        (X (Fin.last s)) := by
    intro X Y h1 h2
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, h1.1]
    | cast j =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, ← h2, h1.1]
      | cast j =>
        rw [Fin.snoc_castSucc]
        induction j using Fin.lastCases with
        | last => rw [h1.2.1, ← h2, h1.1]
        | cast k => rw [h1.2.2]
  refine stack_eq_of_compat (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.isPairing
    (Diagram.id (s + 2)).bend.flip.isPairing (isPairing_idPartner (s + 1)) ?_ ?_ ?_
  · intro X Y Z h1 h2
    rw [compat_bendPartner_cupCapPartner_iff] at h1
    rw [compat_flipPartner_bendPartner_idPartner_iff] at h2
    unfold Compat
    rw [forall_idPartner_iff]
    intro i
    simp only [Sum.elim_inl, Sum.elim_inr]
    induction i using Fin.lastCases with
    | last => rw [h1.1, h2.2, ← h1.2.1, h2.1]
    | cast k => rw [h1.2.2, h2.1]
  · intro X Z h
    unfold Compat at h
    rw [forall_idPartner_iff] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    refine ⟨Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (X (Fin.last s)))
      (X (Fin.last s)), ?_, ?_⟩
    · rw [compat_bendPartner_cupCapPartner_iff]
      simp
    · rw [compat_flipPartner_bendPartner_idPartner_iff]
      simp [h]
  · intro X Y Y' Z h1 h2 h1' h2'
    rw [compat_bendPartner_cupCapPartner_iff] at h1 h1'
    rw [compat_flipPartner_bendPartner_idPartner_iff] at h2 h2'
    rw [hY X Y h1 h2.2, hY X Y' h1' h2'.2]

/-- The snake identity for diagrams: the pairing. -/
theorem Diagram.bend_cupCap_comp_flip (s : ℕ) :
    (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.comp (Diagram.id (s + 2)).bend.flip =
      Diagram.id (s + 1) :=
  Subtype.ext (congrArg Prod.fst (stack_bendPartner_cupCapPartner s))

/-- The snake identity for diagrams: no loop is closed. -/
theorem Diagram.bend_cupCap_loops_flip (s : ℕ) :
    (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.loops (Diagram.id (s + 2)).bend.flip =
      0 :=
  congrArg Prod.snd (stack_bendPartner_cupCapPartner s)

end snake

section linear

variable {k : Type*} [CommRing k] {l n : ℕ}

/-- Stacking a diagram with one more strand on its right on top of `l` strands followed by a
cup bends the last bottom strand of the diagram. -/
theorem Diagram.comp_tensor_cup (d : Diagram (l + 1) n) :
    Diagram.comp (l := l) (m := l + 2) (p := n + 1) ((Diagram.id l).tensor Diagram.cup)
      (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) = d.bend :=
  Subtype.ext (congrArg Prod.fst (stack_bend d.isPairing))

/-- Bending a strand closes no loop. -/
theorem Diagram.loops_tensor_cup (d : Diagram (l + 1) n) :
    Diagram.loops (l := l) (m := l + 2) (p := n + 1) ((Diagram.id l).tensor Diagram.cup)
      (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) = 0 :=
  congrArg Prod.snd (stack_bend d.isPairing)

/-- Composing a combination of diagrams, with one more strand on its right, with `l` strands
followed by a cup bends the last bottom strand of each diagram. -/
theorem compose_tensorLin_cup (δ : k) (a : Diagram (l + 1) n →₀ k) :
    compose (l := l) (m := l + 2) (p := n + 1) δ
        (tensorLin (Finsupp.single (Diagram.id l) 1) (Finsupp.single Diagram.cup 1))
        (tensorLin (m := l + 1) (m' := 1) a (Finsupp.single (Diagram.id 1) 1)) =
      Finsupp.mapDomain Diagram.bend a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Finsupp.mapDomain_add]
  | single d r =>
    have e1 : tensorLin (m := l) (m' := 0) (Finsupp.single (Diagram.id l) (1 : k))
        (Finsupp.single Diagram.cup 1) =
        Finsupp.single ((Diagram.id l).tensor Diagram.cup) 1 := by
      simp [tensorLin]
    have e2 : tensorLin (m := l + 1) (m' := 1) (Finsupp.single d r)
        (Finsupp.single (Diagram.id 1) 1) =
        Finsupp.single (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) r := by
      simp [tensorLin]
    rw [e1, e2, compose_single_single, Diagram.comp_tensor_cup, Diagram.loops_tensor_cup,
      Finsupp.mapDomain_single, pow_zero, mul_one, one_mul]

/-- Bending the last bottom strand of a combination of diagrams loses no information. -/
theorem compose_tensorLin_cup_injective (δ : k) :
    Function.Injective fun a : Diagram (l + 1) n →₀ k =>
      compose (l := l) (m := l + 2) (p := n + 1) δ
        (tensorLin (Finsupp.single (Diagram.id l) 1) (Finsupp.single Diagram.cup 1))
        (tensorLin (m := l + 1) (m' := 1) a (Finsupp.single (Diagram.id 1) 1)) := by
  intro a b h
  simp only [compose_tensorLin_cup] at h
  exact Finsupp.mapDomain_injective Diagram.bend_injective h

/-- A family of sets of combinations of diagrams that is closed under composition with
arbitrary combinations below and under adding a strand on the right, and that has a nonzero
member, has a nonzero member without bottom points. -/
theorem exists_ne_zero_of_closed (δ : k) (P : ∀ m n : ℕ, (Diagram m n →₀ k) → Prop)
    (hcomp : ∀ (l m n : ℕ) (u : Diagram l m →₀ k) (x : Diagram m n →₀ k),
      P m n x → P l n (compose δ u x))
    (htens : ∀ (m n : ℕ) (x : Diagram m n →₀ k),
      P m n x → P (m + 1) (n + 1) (tensorLin x (Finsupp.single (Diagram.id 1) 1)))
    {m n : ℕ} (a : Diagram m n →₀ k) (ha : P m n a) (ha0 : a ≠ 0) :
    ∃ (N : ℕ) (b : Diagram 0 N →₀ k), P 0 N b ∧ b ≠ 0 := by
  induction m generalizing n with
  | zero => exact ⟨n, a, ha, ha0⟩
  | succ m ih =>
    refine ih (n := n + 1) _ (hcomp m (m + 2) (n + 1)
      (tensorLin (Finsupp.single (Diagram.id m) 1) (Finsupp.single Diagram.cup 1)) _
      (htens (m + 1) n a ha)) fun h0 => ha0 ?_
    apply compose_tensorLin_cup_injective δ
    simp only [h0]
    simp

end linear

end CatLib.TemperleyLieb

/-
Bending the last bottom point of a Temperley–Lieb diagram to the top commutes with stacking
diagrams on top.
-/

/-!
# Bending and stacking

Bending moves the last bottom point of a strip to the right end of its top edge
(`bendPartner`, `Diagram.bend`). This file computes the colouring matrix of a bent pairing and
proves that bending is natural with respect to stacking on top: a pairing with one more strand
on the right, stacked on a bent pairing, gives the bent stack with the same closed loops
(`stack_bendPartner_tensorPartner`). The linear extension `bendLin` to combinations of diagrams
is injective and satisfies the same law for `compose` (`compose_bendLin_tensorLin`).
-/

namespace CatLib.TemperleyLieb

open Sum

section raw

variable {s n n' : ℕ}

/-- Bending a pairing without fixed points gives a pairing without fixed points. -/
theorem isPairing_bendPartner {w : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n}
    (hw : IsPairing w ∅) : IsPairing (bendPartner w) ∅ := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [bendPartner, hw.1 _]
  · simp only [bendPartner, Set.mem_empty_iff_false, iff_false]
    intro e
    have h := (hw.2 ((bendEquiv s n).symm x)).1 ((bendEquiv s n).injective (by simpa using e))
    exact Set.notMem_empty _ h

/-- The colouring matrix of a bent pairing: the colour of the last top point is moved to the
last bottom point. -/
theorem colMatrix_bendPartner (C : Type*) (w : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n)
    (X : Fin s → C) (Y : Fin (n + 1) → C) :
    colMatrix C (bendPartner w) X Y =
      colMatrix C w (Fin.snoc X (Y (Fin.last n))) (Fin.init Y) := by
  classical
  unfold colMatrix wt
  simp only [compat_bendPartner_iff]
  rfl

/-- Bending commutes with stacking on top: stacking a pairing with one more strand on the right
on a bent pairing is bending the stack, with the same closed loops. -/
theorem stack_bendPartner_tensorPartner {v : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n}
    {a : Fin n ⊕ Fin n' → Fin n ⊕ Fin n'} (hv : IsPairing v ∅) (ha : IsPairing a ∅) :
    (stack (bendPartner v) (tensorPartner a (idPartner 1))).2 = (stack v a).2 ∧
      (stack (bendPartner v) (tensorPartner a (idPartner 1))).1 = bendPartner (stack v a).1 := by
  classical
  have hva := isPairing_stack hv ha
  have hT := isPairing_tensorPartner ha (isPairing_idPartner 1)
  have hB := isPairing_bendPartner hv
  have e1 := colMatrix_mul (C := Bool) hB hT
  have e2 : colMatrix Bool (bendPartner v) * colMatrix Bool (tensorPartner a (idPartner 1)) =
      2 ^ (stack v a).2 • colMatrix Bool (bendPartner (stack v a).1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_bendPartner]
    simp only [colMatrix_bendPartner, colMatrix_tensorPartner, colMatrix_idPartner]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) hv ha)
      (Fin.snoc X (Z (Fin.last n')))) (Fin.init Z)
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1
    rw [← k1]
    have k2 := sum_fin_add_pi (C := Bool) (m := n) (m' := 1) (fun Y₁ Y₂ =>
      colMatrix Bool v (Fin.snoc X (Y₂ 0)) Y₁ *
        (colMatrix Bool a Y₁ (Fin.init Z) *
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ) Y₂ (fun j => Z (Fin.natAdd n' j))))
    refine Eq.trans k2 ?_
    refine Finset.sum_congr rfl fun Y₁ _ => ?_
    rw [Finset.sum_eq_single (fun j : Fin 1 => Z (Fin.natAdd n' j))]
    · rw [Matrix.one_apply_eq, mul_one]
      rfl
    · intro Y₂ _ hne
      rw [Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e1, Fintype.card_bool] at e2
  exact eq_of_pow_smul_colMatrix_eq (isPairing_stack hB hT) (isPairing_bendPartner hva) e2

end raw

section close

variable {s : ℕ}

/-- The colouring matrix of the bent identity pairing. -/
theorem colMatrix_bendPartner_idPartner (C : Type*) [DecidableEq C] (X : Fin s → C)
    (Y : Fin (s + 2) → C) :
    colMatrix C (bendPartner (idPartner (s + 1))) X Y =
      (1 : Matrix (Fin (s + 1) → C) (Fin (s + 1) → C) ℕ)
        (Fin.snoc X (Y (Fin.last (s + 1)))) (Fin.init Y) := by
  rw [colMatrix_bendPartner, colMatrix_idPartner]

/-- Stacking the reflected bent identity pairing on the bent identity pairing closes one loop
and leaves the identity pairing. -/
theorem stack_bendPartner_idPartner_flipPartner :
    stack (bendPartner (idPartner (s + 1))) (flipPartner (bendPartner (idPartner (s + 1)))) =
      (idPartner s, 1) := by
  classical
  have hκ := isPairing_bendPartner (isPairing_idPartner (s + 1))
  have e1 := colMatrix_mul (C := Bool) hκ (isPairing_flipPartner hκ)
  have e2 : colMatrix Bool (bendPartner (idPartner (s + 1))) *
      colMatrix Bool (flipPartner (bendPartner (idPartner (s + 1)))) =
      2 ^ 1 • colMatrix Bool (idPartner s) := by
    ext X X'
    rw [Matrix.mul_apply, colMatrix_flipPartner, Matrix.smul_apply, colMatrix_idPartner]
    simp only [Matrix.transpose_apply, colMatrix_bendPartner_idPartner]
    have k2 := sum_fin_add_pi (C := Bool) (m := s + 1) (m' := 1) (fun Y₁ Y₂ =>
      (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X (Y₂ 0)) Y₁ *
        (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X' (Y₂ 0)) Y₁)
    refine Eq.trans k2 ?_
    rw [Finset.sum_comm]
    have k3 : ∀ Y₂ : Fin 1 → Bool, (∑ Y₁ : Fin (s + 1) → Bool,
        (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X (Y₂ 0)) Y₁ *
          (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X' (Y₂ 0)) Y₁) =
        (1 : Matrix (Fin s → Bool) (Fin s → Bool) ℕ) X X' := by
      intro Y₂
      rw [Finset.sum_eq_single (Fin.snoc X (Y₂ 0))]
      · rw [Matrix.one_apply_eq, one_mul, Matrix.one_apply, Matrix.one_apply]
        by_cases h : X = X'
        · rw [ite_eq_left h, ite_eq_left (by rw [h])]
        · rw [ite_eq_right h, ite_eq_right]
          intro h'
          apply h
          have := congrArg Fin.init h'
          rw [Fin.init_snoc, Fin.init_snoc] at this
          exact this.symm
      · intro Y₁ _ hne
        rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun Y₂ _ => k3 Y₂]
    simp
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h1, h2⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hκ (isPairing_flipPartner hκ))
    (isPairing_idPartner s) e2
  exact Prod.ext h2 h1

end close

namespace Diagram

variable {s n n' : ℕ}

/-- Bending commutes with stacking on top: a diagram with one more strand on the right stacked
on a bent diagram is the bent stack. -/
theorem bend_comp (v : Diagram (s + 1) n) (a : Diagram n n') :
    v.bend.comp (a.tensor (Diagram.id 1)) = (v.comp a).bend :=
  Subtype.ext (stack_bendPartner_tensorPartner v.isPairing a.isPairing).2

/-- Stacking on a bent diagram closes the same loops as stacking on the diagram. -/
theorem bend_loops (v : Diagram (s + 1) n) (a : Diagram n n') :
    v.bend.loops (a.tensor (Diagram.id 1)) = v.loops a :=
  (stack_bendPartner_tensorPartner v.isPairing a.isPairing).1

end Diagram

variable {k : Type*} [CommRing k] {s n n' : ℕ}

/-- Bending the last bottom point to the top, extended linearly to combinations of diagrams. -/
noncomputable def bendLin : (Diagram (s + 1) n →₀ k) →ₗ[k] (Diagram s (n + 1) →₀ k) :=
  Finsupp.lmapDomain k k Diagram.bend

/-- Bending a diagram with a coefficient. -/
theorem bendLin_single (d : Diagram (s + 1) n) (r : k) :
    bendLin (Finsupp.single d r) = Finsupp.single d.bend r := by
  simp [bendLin, Finsupp.lmapDomain_apply]

/-- The coefficient of a bent diagram in a bent combination is the coefficient of the
diagram. -/
theorem bendLin_apply_bend (w : Diagram (s + 1) n →₀ k) (d : Diagram (s + 1) n) :
    bendLin w d.bend = w d := by
  simp only [bendLin, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective Diagram.bend_injective w d

/-- Bending commutes with composition on top: composing a bent combination with a morphism that
has one more strand on the right is bending the composite. -/
theorem compose_bendLin_tensorLin (δ : k) (v : Diagram (s + 1) n →₀ k) (a : Diagram n n' →₀ k) :
    compose δ (bendLin v) (tensorLin a (Finsupp.single (Diagram.id 1) 1)) =
      bendLin (compose δ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [h₁, h₂]
    | single e r' =>
      rw [bendLin_single, tensorLin_single_single, compose_single_single, compose_single_single,
        bendLin_single, Diagram.bend_comp, Diagram.bend_loops, mul_one]

end CatLib.TemperleyLieb
