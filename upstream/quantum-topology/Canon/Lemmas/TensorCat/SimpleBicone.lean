/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite direct sums of simple objects: closure properties and the Jordan–Hölder induction.
-/
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! # Finite direct sums of simple objects -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A zero object is the direct sum of the empty family, whatever property `P` is asked of
the summands. -/
theorem exists_bicone_of_isZero (P : C → Prop) {X : C} (h : IsZero X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  refine ⟨0, Fin.elim0, ⟨X, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun i => i.elim0, ⟨?_, ?_⟩, ⟨Iso.refl _⟩⟩
  · exact { lift := fun s => h.from_ s.pt
            fac := fun s j => j.as.elim0
            uniq := fun s m _ => h.eq_of_tgt _ _ }
  · exact { desc := fun s => h.to_ s.pt
            fac := fun s j => j.as.elim0
            uniq := fun s m _ => h.eq_of_src _ _ }

/-- A zero object is the direct sum of the empty family of simple objects. -/
theorem exists_bicone_simple_of_isZero {X : C} (h : IsZero X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  exists_bicone_of_isZero (fun Y => Simple Y) h

/-- The bicone with one summand `X`, point `X` and identities as inclusion and projection. -/
def oneSummandBicone (X : C) : Bicone (fun _ : Fin 1 => X) where
  pt := X
  π _ := 𝟙 X
  ι _ := 𝟙 X
  ι_π i j := by
    have : i = j := Subsingleton.elim i j
    subst this
    simp

/-- The bicone with one summand is a biproduct bicone. -/
def oneSummandBiconeIsBilimit (X : C) : (oneSummandBicone X).IsBilimit where
  isLimit :=
    { lift := fun s => s.π.app ⟨0⟩
      fac := fun s j => by
        obtain ⟨j⟩ := j
        have : j = 0 := Subsingleton.elim j 0
        subst this
        simp [oneSummandBicone]
      uniq := fun s m h => by
        have := h ⟨0⟩
        simp only [oneSummandBicone, Bicone.toCone_π_app] at this
        exact (Category.comp_id m).symm.trans this }
  isColimit :=
    { desc := fun s => s.ι.app ⟨0⟩
      fac := fun s j => by
        obtain ⟨j⟩ := j
        have : j = 0 := Subsingleton.elim j 0
        subst this
        simp [oneSummandBicone]
      uniq := fun s m h => by
        have := h ⟨0⟩
        simp only [oneSummandBicone, Bicone.toCocone_ι_app] at this
        exact (Category.id_comp m).symm.trans this }

/-- A simple object is the point of a biproduct bicone of one simple object. -/
theorem exists_bicone_simple_of_simple (X : C) [Simple X] :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨1, fun _ => X, oneSummandBicone X, fun _ => inferInstance, ⟨oneSummandBiconeIsBilimit X⟩,
    ⟨Iso.refl _⟩⟩

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are finite direct sums of objects with a property `P`, then so is `X`. -/
theorem exists_bicone_of_binaryBicone (P : C → Prop) {Y Z : C} (c : BinaryBicone Y Z)
    (hc : c.IsBilimit)
    (hY : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (hZ : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (c.pt ≅ b.pt) := by
  classical
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨f⟩⟩ := hY
  obtain ⟨n, T, b', hT, ⟨hb'⟩, ⟨g⟩⟩ := hZ
  -- the family of all summands, indexed by `Fin m ⊕ Fin n`
  let U : Fin m ⊕ Fin n → C := Sum.elim S T
  let d : Bicone U :=
    { pt := c.pt
      π := fun j => match j with
        | Sum.inl i => c.fst ≫ f.hom ≫ b.π i
        | Sum.inr i => c.snd ≫ g.hom ≫ b'.π i
      ι := fun j => match j with
        | Sum.inl i => b.ι i ≫ f.inv ≫ c.inl
        | Sum.inr i => b'.ι i ≫ g.inv ≫ c.inr
      ι_π := fun j j' => by
        rcases j with i | i <;> rcases j' with i' | i'
        · by_cases h : i = i'
          · subst h; rw [dite_eq_left rfl]
            change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.fst ≫ f.hom ≫ b.π i = 𝟙 (S i)
            simp
          · rw [dite_eq_right (fun h' => h (Sum.inl.inj h'))]
            change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.fst ≫ f.hom ≫ b.π i' = 0
            simp [bicone_ι_π_ne _ h]
        · rw [dite_eq_right (by simp)]
          change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.snd ≫ g.hom ≫ b'.π i' = 0
          simp
        · rw [dite_eq_right (by simp)]
          change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.fst ≫ f.hom ≫ b.π i' = 0
          simp
        · by_cases h : i = i'
          · subst h; rw [dite_eq_left rfl]
            change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.snd ≫ g.hom ≫ b'.π i = 𝟙 (T i)
            simp
          · rw [dite_eq_right (fun h' => h (Sum.inr.inj h'))]
            change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.snd ≫ g.hom ≫ b'.π i' = 0
            simp [bicone_ι_π_ne _ h] }
  have hd : d.IsBilimit := isBilimitOfTotal d (by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl) =
        c.fst ≫ c.inl := by
      have := IsBilimit.total hb
      calc ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl)
          = c.fst ≫ f.hom ≫ (∑ i : Fin m, b.π i ≫ b.ι i) ≫ f.inv ≫ c.inl := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = c.fst ≫ c.inl := by rw [this]; simp
    have h2 : ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr) =
        c.snd ≫ c.inr := by
      have := IsBilimit.total hb'
      calc ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr)
          = c.snd ≫ g.hom ≫ (∑ i : Fin n, b'.π i ≫ b'.ι i) ≫ g.inv ≫ c.inr := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = c.snd ≫ c.inr := by rw [this]; simp
    change ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl) +
      ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr) = 𝟙 c.pt
    rw [h1, h2]
    exact IsBilimit.binary_total hc)
  -- reindex by `Fin (m + n)`
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  refine ⟨m + n, U ∘ e, d.whisker e, ?_, ⟨(d.whiskerIsBilimitIff e).symm hd⟩,
    ⟨Iso.refl _⟩⟩
  intro i
  rcases h : e i with j | j
  · simpa [U, h] using hS j
  · simpa [U, h] using hT j

/-- A simple object that is a direct sum of a finite family of objects is isomorphic to one
of the summands (and there is at least one summand). -/
theorem exists_iso_of_simple_of_bicone {X : C} [Simple X] {n : ℕ} {S : Fin n → C}
    (b : Bicone S) (hb : b.IsBilimit) (e : X ≅ b.pt) : ∃ i, Nonempty (X ≅ S i) := by
  classical
  -- some summand is not killed, since the identity of `X` is not zero
  have htot := IsBilimit.total hb
  have hex : ∃ i, b.ι i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : 𝟙 b.pt = 0 := by rw [← htot]; simp [hcon]
    have h1 : 𝟙 X = 0 := by
      calc 𝟙 X = e.hom ≫ 𝟙 b.pt ≫ e.inv := by simp
        _ = 0 := by rw [h0]; simp
    exact id_nonzero X h1
  obtain ⟨i, hi⟩ := hex
  have hmono : Mono (b.ι i ≫ e.inv) :=
    (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
  have hne : b.ι i ≫ e.inv ≠ 0 := by
    intro h
    apply hi
    calc b.ι i = (b.ι i ≫ e.inv) ≫ e.hom := by simp
      _ = 0 := by rw [h]; simp
  have hiso : IsIso (b.ι i ≫ e.inv) := isIso_of_mono_of_nonzero hne
  exact ⟨i, ⟨(asIso (b.ι i ≫ e.inv)).symm⟩⟩

end Preadditive

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite direct sum of simple objects whose endomorphisms are exactly the scalars is
simple: among the simple summands there is one (else the identity is zero) and only one
(else two of the projections onto summands are non-zero scalars with product zero). -/
theorem simple_of_exists_bicone_simple_of_bijective {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hb : Function.Bijective (algebraMap k (End X))) : Simple X := by
  classical
  obtain ⟨n, S, b, hS, ⟨hbl⟩, ⟨e⟩⟩ := h
  -- the idempotent of `X` cut out by the `i`-th summand
  let p : Fin n → (X ⟶ X) := fun i => e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hp_ne : ∀ i, p i ≠ 0 := by
    intro i h0
    have h1 : b.ι i ≫ e.inv ≫ p i ≫ e.hom ≫ b.π i = 𝟙 (S i) := by
      simp [p]
    rw [h0] at h1
    simp only [zero_comp, comp_zero] at h1
    exact id_nonzero (S i) h1.symm
  have hp_mul : ∀ i j, i ≠ j → p i ≫ p j = 0 := by
    intro i j hij
    simp only [p, Category.assoc, Iso.inv_hom_id_assoc]
    rw [bicone_ι_π_ne_assoc b hij]
    simp
  have hsum : ∑ i, p i = 𝟙 X := by
    have := IsBilimit.total hbl
    calc ∑ i, p i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp only [p, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by rw [this]; simp
  -- at most one summand
  have hsub : ∀ i j : Fin n, i = j := by
    intro i j
    by_contra hij
    obtain ⟨a, ha⟩ := hb.2 (End.of (p i))
    obtain ⟨c, hc⟩ := hb.2 (End.of (p j))
    have h0 : algebraMap k (End X) (c * a) = algebraMap k (End X) 0 := by
      rw [map_mul, map_zero, ha, hc]
      exact End.ext (hp_mul i j hij)
    rcases mul_eq_zero.mp (hb.1 h0) with h | h
    · exact hp_ne j (congrArg End.asHom (hc.symm.trans (by rw [h,map_zero]; rfl)))
    · exact hp_ne i (congrArg End.asHom (ha.symm.trans (by rw [h,map_zero]; rfl)))
  -- at least one summand
  have hne : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exfalso
      have h1 : (𝟙 X : X ⟶ X) = 0 := by rw [← hsum]; simp
      have h2 : algebraMap k (End X) 1 = algebraMap k (End X) 0 := by
        rw [map_one, map_zero]; exact End.ext h1
      exact one_ne_zero (hb.1 h2)
    · exact h0
  let i₀ : Fin n := ⟨0, hne⟩
  have hid : e.hom ≫ b.π i₀ ≫ b.ι i₀ ≫ e.inv = 𝟙 X := by
    rw [← hsum]
    have : (Finset.univ : Finset (Fin n)) = {i₀} := by
      ext i; simpa using hsub i i₀
    rw [this, Finset.sum_singleton]
  have := hS i₀
  refine Simple.of_iso (Y := S i₀) ⟨e.hom ≫ b.π i₀, b.ι i₀ ≫ e.inv, ?_, ?_⟩
  · simpa using hid
  · simp

end Linear

end TensorCat
