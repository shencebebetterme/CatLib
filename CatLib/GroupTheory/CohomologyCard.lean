/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:11:50 +08:00
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # The order of a finite group annihilates its positive cohomology

Multiplication by the order factors through the representation coinduced
from the identity subgroup. Shapiro's lemma makes this middle term acyclic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

private def traceCoind [Fintype G] :
    Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) ⟶ A :=
  Rep.ofHom {
    toFun := fun f => ∑ g : G, A.ρ g⁻¹ (f.val g)
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum]
    isIntertwining' := fun x => by
      ext f
      change ∑ g : G, A.ρ g⁻¹ (f.val (g*x)) = A.ρ x (∑ g : G, A.ρ g⁻¹ (f.val g))
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g => ?_
      simp }

instance cohomologyFunctor_additive (n : ℕ) : (groupCohomology.functor k G n).Additive :=
  inferInstanceAs (cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ n).Additive

/-- The order annihilates positive cohomology for every action on the coefficients. -/
theorem cohomologyCard_smul_id [Finite G] (n : ℕ) :
    Nat.card G • 𝟙 (groupCohomology A (n + 1)) = 0 := by
  let := Fintype.ofFinite G
  let i := (⊥ : Subgroup G).subtype
  let B := Rep.res i A
  let t := Rep.resCoindToHom i A B (𝟙 _)
  have factor : t ≫ traceCoind A = Nat.card G • 𝟙 A := by
    ext x
    change ∑ g : G, A.ρ g⁻¹ (A.ρ g x) = Nat.card G • x
    simp [Nat.card_eq_fintype_card]
  have hzero : Limits.IsZero (groupCohomology (Rep.coind i B) (n + 1)) :=
    (isZero_groupCohomology_succ_of_subsingleton B n).of_iso (coindIso B _)
  let F := groupCohomology.functor k G (n + 1)
  have h := congrArg F.map factor
  rw [Functor.map_comp, F.map_nsmul, CategoryTheory.Functor.map_id, hzero.eq_of_src (F.map (traceCoind A)) 0,
    Limits.comp_zero] at h
  exact h.symm

/-- Positive cohomology vanishes if the group order admits equivariant division. -/
theorem cohomology_isZero_of_card_smul [Finite G] (φ : A ⟶ A)
    (hφ : ∀ x : A, φ.hom (Nat.card G • x) = x) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) := by
  let F := groupCohomology.functor k G (n + 1)
  have h : (Nat.card G • 𝟙 A) ≫ φ = 𝟙 A := by
    ext x
    exact hφ x
  have w := congrArg F.map h
  erw [Functor.map_comp, F.map_nsmul, CategoryTheory.Functor.map_id, cohomologyCard_smul_id A n,
    Limits.zero_comp] at w
  exact (Limits.IsZero.iff_id_eq_zero _).mpr w.symm

end CatLib
