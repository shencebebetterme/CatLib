/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:29:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.Fitting
public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums

/-!
# Finite abelian categories and their opposites (EGNO Remark 1.8.7)

Composition length is additive on reversed short exact sequences. A projective
separator in the opposite category comes from an injective coseparator. This
intrinsic proof allows unrelated universes for objects, morphisms and scalars.
-/

@[expose] public section

namespace CatLib

open CategoryTheory Limits Opposite

variable {C : Type*} [Category* C]

/-- Dualizing the universal property of a projective cover gives an injective hull. -/
theorem IsProjectiveCover.unop {P X : Cᵒᵖ} {p : P ⟶ X} (hp : IsProjectiveCover p) :
    IsInjectiveHull p.unop where
  injective := by have := hp.projective; infer_instance
  mono := by have := hp.epi; infer_instance
  factors j hj mj := by
    obtain ⟨f, hf, eq⟩ := hp.factors j.op (Injective.injective_iff_projective_op.mp hj)
      (by infer_instance)
    exact ⟨f.unop, inferInstance, congrArg Quiver.Hom.unop eq⟩

variable [Abelian C] (k : Type*) [Field k] [Linear k C]

/-- The opposite of a locally finite category is locally finite. -/
theorem LocallyFinite.op [LocallyFinite k C] : LocallyFinite k Cᵒᵖ where
  hom_finite X Y := by
    let e : (X ⟶ Y) →ₗ[k] (Y.unop ⟶ X.unop) :=
      { toFun := Quiver.Hom.unop
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective e (fun _ _ h => Quiver.Hom.unop_inj h)
  finite_length X := by
    let s (Y : Cᵒᵖ) := (LocallyFinite.finite_length (k := k) Y.unop).some
    apply HasFiniteLength.of_measure (fun Y => (s Y).length) _ _ X
    · intro Y nz
      apply Nat.pos_of_ne_zero
      intro h
      exact nz ((s Y).isZero_of_factors_eq_zero (Multiset.card_eq_zero.mp h)).op
    · intro S hS
      rw [Nat.add_comm]
      exact (congrArg Multiset.card (ObjectCompositionSeries.factors_shortExact k S.unop
        hS.unop (s S.X₃) (s S.X₂) (s S.X₁))).trans (Multiset.card_add _ _)

variable [FiniteAbelianCategory k C]

/-- An injective coseparator becomes a projective separator on reversing arrows. -/
theorem FiniteAbelianCategory.op : FiniteAbelianCategory k Cᵒᵖ := by
  have := LocallyFinite.op k (C := C)
  obtain ⟨I, inj, sep⟩ := FiniteAbelianCategory.exists_injective_coseparator k (C := C)
  have := Injective.injective_iff_projective_op.mp inj
  exact FiniteAbelianCategory.ofProjectiveSeparator k (Opposite.op I) ((isSeparator_op_iff I).mpr sep)

include k in
/-- Every object of a finite abelian category has an injective hull. -/
theorem FiniteAbelianCategory.exists_injective_hull (X : C) :
    ∃ (I : C) (i : X ⟶ I), IsInjectiveHull i := by
  have := FiniteAbelianCategory.op k (C := C)
  obtain ⟨P, p, hp⟩ := FiniteAbelianCategory.exists_projective_cover k (Opposite.op X)
  exact ⟨P.unop, p.unop, hp.unop⟩

end CatLib
