/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:42:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.MinimalCoverDimension
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.HopfBimoduleObject

/-! # Exact actions and the stable radical

For a finite module category with an additive dimension coming from a
conservative functor to the acting category, minimize the ratio in
`exists_minimal_projective_ratio`. Every translate of a minimizing
cover is still a cover. Thus its kernel lies in the radical after
*every* translation. Vanishing of this stable radical forces exactness.

This is the dimension argument for simple algebras in the direction of
Coulembier–Stroiński–Zorman, *Simple algebras and exact module categories*,
Theorem 7.1. We need only the radical on maps into projective objects.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FiniteTensorCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- The radical condition after all translations, tested against simple quotients. -/
def InStableRadical (C : Type*) [Category* C] [MonoidalCategory C]
    {M : Type*} [Category* M] [Abelian M] [MonoidalLeftAction C M]
    {T Q : M} (f : T ⟶ Q) : Prop :=
  ∀ (X : C) (S : M) [Simple S] (g : X ⊙ₗ Q ⟶ S), X ⊴ₗ f ≫ g = 0

namespace InStableRadical
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
  [MonoidalLeftAction C M] {T Q : M} {f : T ⟶ Q}

theorem postcomp (h : InStableRadical C f) {R : M} (g : Q ⟶ R) :
    InStableRadical C (f ≫ g) := by
  intro X S hs b
  rw [actionHomRight_comp, Category.assoc]
  exact h X S _

theorem translate (h : InStableRadical C f) (Y : C) : InStableRadical C (Y ⊴ₗ f) := by
  intro X S hs g
  apply (cancel_epi (αₗ X Y T).hom).mp
  simpa only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc, comp_zero]
    using h (X ⊗ Y) S ((αₗ X Y Q).hom ≫ g)

end InStableRadical

/-- Translation by any object in a rigid category preserves projectives. -/
theorem projective_translate {C M : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [Category* M] [MonoidalLeftAction C M] (X : C) (m : M) [hm : Projective m] :
    Projective (X ⊙ₗ m) := by
  let := (actionDualAdjunction M (ᘁ(ᘁX)) (ᘁX)).isLeftAdjoint
  exact (actionDualAdjunction M (ᘁX) X).map_projective m hm

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteTensorCategory k C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]

omit [Abelian M] in
include k in
/-- A single nonzero object sending `m` to a projective suffices for exactness at `m`.
Indeed every projective `R` is a retract of `(R ⊗ Pᘁ) ⊗ P`. -/
theorem projective_action_of_one {P : C} (nz : ¬ IsZero P) {m : M}
    (h : Projective (P ⊙ₗ m)) (R : C) [Projective R] : Projective (R ⊙ₗ m) := by
  have := RingCategory.simpleUnit (C := C) k
  have := (coevaluation_mono_evaluation_epi P (Pᘁ : C) (mt (IsZero.iff_id_eq_zero P).mpr nz)).2
  let := (tensorLeftAdjunction (ᘁR) R).isLeftAdjoint
  have : Epi (R ◁ ε_ P (Pᘁ : C)) :=
    inferInstanceAs (Epi ((tensorLeft R).map (ε_ P (Pᘁ : C))))
  let p := (α_ R (Pᘁ : C) P).hom ≫ R ◁ ε_ P (Pᘁ : C) ≫ (ρ_ R).hom
  have : Epi p := by unfold p; infer_instance
  let r : Retract R ((R ⊗ (Pᘁ : C)) ⊗ P) :=
    ⟨Projective.factorThru (𝟙 R) p, p, Projective.factorThru_comp ..⟩
  have ht := Projective.of_iso (αₗ (R ⊗ (Pᘁ : C)) P m).symm
    (projective_translate (R ⊗ (Pᘁ : C)) (P ⊙ₗ m))
  exact @Retract.projective _ _ _ _ (r.map (actionRight C m)) ht

variable [IsAlgClosed k] [Linear k M] [FiniteAbelianCategory k M]
  [∀ m : M, PreservesFiniteColimits (actionRight C m)]
  (U : M ⥤ C) [U.Additive] [U.PreservesEpimorphisms] [U.ReflectsIsomorphisms]

attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

set_option maxHeartbeats 600000 in
/-- Every translate of a cover realizing the minimal ratio is still a projective cover. -/
theorem exists_stable_cover (act : ∀ (X : C) (m : M), U.obj (X ⊙ₗ m) ≅ X ⊗ U.obj m) (m : M) :
    ∃ (P : C) (Q : M) (q : Q ⟶ P ⊙ₗ m), ¬ IsZero P ∧ IsProjectiveCover q ∧
      ∀ X : C, IsProjectiveCover (X ⊴ₗ q) := by
  have : (actionRight C m).Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨P,Q,q,hP,nz,hq,min⟩ := exists_minimal_projective_ratio k U (actionRight C m)
  refine ⟨P,Q,q,nz,hq,?_⟩
  intro X
  have := hq.epi
  have := hq.projective
  have := projective_translate X Q
  have := (actionLeft_exact (M := M) X).2
  have : Epi (X ⊴ₗ q) := inferInstanceAs (Epi ((actionLeft M X).map q))
  apply isProjectiveCover_of_fpDim_le k U
  intro S s hS es
  have := projective_tensor_left X P
  refine le_trans ?_ (min (X ⊗ P) (s ≫ (αₗ X P m).inv))
  rw [fpDim_iso k (act X Q), fpDim_tensor, fpDim_tensor]
  exact le_of_eq (by field_simp [(fpDim_of_nonzero k nz).ne'])

/-- Stable radical zero on maps to projectives implies exactness of the action. -/
theorem exact_of_stable_radical_zero
    (act : ∀ (X : C) (m : M), U.obj (X ⊙ₗ m) ≅ X ⊗ U.obj m)
    (rad : ∀ {T Q : M} [Projective Q] (f : T ⟶ Q), InStableRadical C f → f = 0) :
    IsExactModuleAction C M := by
  intro R hR m
  obtain ⟨P,Q,q,nz,hq,stable⟩ := exists_stable_cover k U act m
  have := hq.projective
  have := hq.epi
  have : Mono q := by
    apply Abelian.mono_of_kernel_ι_eq_zero
    apply rad
    intro X S hS g
    obtain ⟨b,rfl⟩ := (stable X).factors_to_simple k g
    have := (actionLeft_exact (M := M) X).2
    change (actionLeft M X).map (kernel.ι q) ≫ (actionLeft M X).map q ≫ b = 0
    rw [← Category.assoc, ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  have := isIso_of_mono_of_epi q
  exact projective_action_of_one k nz (Projective.of_iso (asIso q) hq.projective) R

end CatLib
