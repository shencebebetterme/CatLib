/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.SeriesCriteria
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Composition multiplicities from the chain conditions

The number of occurrences of a simple class does not use a field or a
choice of projective covers. The multiset comes from the same composition
series as the coordinates of the Grothendieck group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- The multiset of factors given by the two chain conditions. -/
def compositionFactors (X : C) [IsArtinianObject X] [IsNoetherianObject X] :
    Multiset (SimpleClass C) :=
  (HasFiniteLength.of_chain_conditions X).some.factors

theorem compositionFactors_eq {X : C} [IsArtinianObject X] [IsNoetherianObject X]
    (s : ObjectCompositionSeries X) : compositionFactors X = s.factors :=
  ObjectCompositionSeries.jordanHolder _ _

variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]

theorem compositionFactors_congr {X Y : C} (e : X ≅ Y) :
    compositionFactors X = compositionFactors Y :=
  ObjectCompositionSeries.jordanHolder_of_iso _ _ e

theorem compositionFactors_of_isZero {X : C} (h : IsZero X) :
    compositionFactors X = 0 :=
  compositionFactors_eq (.zero h)

theorem compositionFactors_simple (X : C) [Simple X] :
    compositionFactors X = {SimpleClass.of X} :=
  compositionFactors_eq (.singleton X)

theorem compositionFactors_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    compositionFactors S.X₂ = compositionFactors S.X₁ + compositionFactors S.X₃ :=
  ObjectCompositionSeries.factors_add hS _ _ _

theorem compositionFactors_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    compositionFactors X = compositionFactors Y + compositionFactors (kernel p) := by
  rw [add_comm]
  exact compositionFactors_shortExact (S := ShortComplex.mk _ _ (kernel.condition p))
    { exact := ShortComplex.exact_kernel p }

/-- Composition factors add up along binary direct sums. -/
theorem compositionFactors_biprod (X Y : C) :
    compositionFactors (X ⊞ Y) = compositionFactors X + compositionFactors Y :=
  compositionFactors_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- Composition factors add up along finite direct sums. -/
theorem compositionFactors_biproduct {J : Type} [Fintype J] (f : J → C) :
    compositionFactors (⨁ f) = ∑ j, compositionFactors (f j) := by
  classical
  revert f
  refine Fintype.induction_empty_option (P := fun J _ => ∀ f : J → C,
    compositionFactors (⨁ f) = ∑ j, compositionFactors (f j)) ?_ ?_ ?_ J
  · intro α β _ e ih f
    let := Fintype.ofEquiv β e.symm
    rw [compositionFactors_congr ((biproduct.whiskerEquiv (f := fun a => f (e a)) (g := f) e
      fun _ => Iso.refl _).symm), ih]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro f
    rw [compositionFactors_of_isZero ((IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ fun j => j.elim))]
    simp
  · intro α _ ih f
    let e : ⨁ f ≅ f none ⊞ ⨁ fun a => f (some a) :=
      { hom := biprod.lift (biproduct.π f none) (biproduct.lift fun a => biproduct.π f (some a))
        inv := biproduct.lift fun j => match j with
          | none => biprod.fst
          | some a => biprod.snd ≫ biproduct.π (fun a => f (some a)) a
        hom_inv_id := biproduct.hom_ext _ _ fun j => by cases j <;> simp
        inv_hom_id := by ext <;> simp }
    rw [compositionFactors_congr e, compositionFactors_biprod, ih, Fintype.sum_option]

open scoped Classical in
/-- The multiplicity `[X : s]` of the simple object of class `s` in `X`: the number of successive
quotients of a Jordan–Hölder series of `X` which belong to `s`. It does not depend on the series
by `ObjectCompositionSeries.jordanHolder`.
-/
def compositionMultiplicity (X : C) (s : SimpleClass C) : ℕ :=
  (compositionFactors X).count s

/-- Isomorphic objects have the same multiplicities. -/
theorem compositionMultiplicity_congr {X Y : C} (e : X ≅ Y) : compositionMultiplicity X = compositionMultiplicity Y :=
  funext fun _ => by rw [compositionMultiplicity, compositionMultiplicity, compositionFactors_congr e]

/-- All multiplicities in a zero object vanish. -/
theorem compositionMultiplicity_of_isZero {X : C} (h : IsZero X) (s : SimpleClass C) :
    compositionMultiplicity X s = 0 := by
  classical rw [compositionMultiplicity, compositionFactors_of_isZero h, Multiset.count_zero]

/-- Multiplicities add up along an epimorphism and its kernel. -/
theorem compositionMultiplicity_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (s : SimpleClass C) :
    compositionMultiplicity X s = compositionMultiplicity Y s + compositionMultiplicity (kernel p) s := by
  classical simp [compositionMultiplicity, compositionFactors_of_epi p]

open scoped Classical in
/-- A simple object occurs once in itself, and no other occurs in it. -/
theorem compositionMultiplicity_simple (X : C) [Simple X] (s : SimpleClass C) :
    compositionMultiplicity X s = if SimpleClass.of X = s then 1 else 0 := by
  rw [compositionMultiplicity, compositionFactors_simple, Multiset.count_singleton]
  exact if_congr eq_comm rfl rfl

/-- Multiplicities add up along finite direct sums. -/
theorem compositionMultiplicity_biproduct {J : Type} [Fintype J] (f : J → C) (s : SimpleClass C) :
    compositionMultiplicity (⨁ f) s = ∑ j, compositionMultiplicity (f j) s := by
  classical simp [compositionMultiplicity, compositionFactors_biproduct, Multiset.count_sum']

open scoped Classical in
/-- In a sum of simple objects the multiplicity is the number of summands of that class. -/
theorem compositionMultiplicity_eq_card {X : C} {J : Type} [Fintype J] {f : J → C} [∀ j, Simple (f j)]
    (e : X ≅ ⨁ f) (s : SimpleClass C) :
    compositionMultiplicity X s = (Finset.univ.filter fun j => SimpleClass.of (f j) = s).card := by
  rw [compositionMultiplicity_congr e, compositionMultiplicity_biproduct, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => compositionMultiplicity_simple (f j) s

/-- Only finitely many simple objects occur in an object. -/
theorem finite_compositionMultiplicity_ne_zero (X : C) :
    {s : SimpleClass C | compositionMultiplicity X s ≠ 0}.Finite := by
  classical
  refine (compositionFactors X).toFinset.finite_toSet.subset fun s hs => ?_
  simpa [compositionMultiplicity] using hs

end CatLib
