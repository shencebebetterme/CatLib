/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:21:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteQuasiFrobenius
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import CatLib.TensorCategory.Dominance.Adjoint
public import CatLib.TensorCategory.ExactSequence.Central.ProjectionNaturality

/-! # Exactness of the right adjoint with finite target

In a dominant monoidal adjunction with finite multitensor target, the
right adjoint preserves epimorphisms. Embed the target of an epimorphism
in a projective, tensor by a suitable dual and apply the projection formula.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A dominant left adjoint has faithful right adjoint in a rigid
abelian target with enough projectives. -/
theorem IsDominant.faithful_rightAdjoint {C D : Type*} [Category* C] [Category* D]
    [Abelian D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    [EnoughProjectives D] {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) (dom : IsDominant F) :
    R.Faithful := by
  let (Y : D) : Epi (a.counit.app Y) := by
    obtain ⟨X, ⟨r⟩⟩ := dom.projective_retract (Projective.over Y)
    let p : F.obj X ⟶ Y := r.r ≫ Projective.π Y
    have : Epi p := epi_comp r.r (Projective.π Y)
    exact epi_of_epi_fac ((a.homEquiv X Y).symm_apply_apply p)
  exact a.faithful_R_of_epi_counit_app

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C]

include k in
/-- To test whether a map is epic it suffices to tensor by the right dual
of any object containing its codomain. -/
theorem epi_of_whiskerRight_dual {X Y Z : C} (p : X ⟶ Y) (i : Y ⟶ Z)
    [hi : Mono i] [Epi (p ▷ (Zᘁ))] : Epi p := by
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) hi
    (inferInstanceAs (Epi (cokernel.π i)))
  have : Epi (iᘁ) := (rightDual_shortExact k _ ex).epi_g
  constructor
  intro W f g e
  have h : f ▷ (Zᘁ) = g ▷ (Zᘁ) := by
    apply (cancel_epi (p ▷ (Zᘁ))).mp
    rw [← comp_whiskerRight, ← comp_whiskerRight, e]
  have j : f ▷ (Yᘁ) = g ▷ (Yᘁ) := by
    have : Epi (Y ◁ iᘁ) := inferInstanceAs (Epi ((tensorLeft Y).map (iᘁ)))
    apply (cancel_epi (Y ◁ iᘁ)).mp
    rw [whisker_exchange, whisker_exchange, h]
  apply (cancel_epi (λ_ Y).hom).mp
  apply (tensorRightHomEquiv (𝟙_ C) Y (Yᘁ) W).injective
  simp [tensorRightHomEquiv, j]

variable [FiniteMultitensorCategory k D] {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C}
    (a : F ⊣ R) (dom : IsDominant F)
include k a dom

/-- The right adjoint of a dominant strong monoidal functor with finite
target preserves epimorphisms. Neither linearity nor semisimplicity is assumed. -/
theorem IsDominant.preservesEpis_rightAdjoint : R.PreservesEpimorphisms := by
  constructor
  intro X Y f ef
  obtain ⟨P, i, hp, hi⟩ := FiniteAbelianCategory.mono_projective k
    (fun X _ => injective_of_projective X) Y
  let V := (R.obj P)ᘁ
  have := dom.projective_counit_source k a P
  have : Projective (F.obj V) := Projective.of_iso
    (rightDualIso (HasRightDual.exact (X := F.obj (R.obj P)))
      (mapExactPairing F (R.obj P) V)) (projective_dual _)
  have := projective_tensor_left Y (F.obj V)
  have : Epi (f ▷ F.obj V) := inferInstanceAs (Epi ((tensorRight _).map f))
  let r := ProjectiveLifting.sectionOfEpi (f ▷ F.obj V)
  have : Epi (R.map (f ▷ F.obj V)) := inferInstanceAs (Epi (r.map R).r)
  have : Epi (R.map f ▷ V) := by
    apply epi_of_epi_fac (show (rightFormula a X V).inv ≫ R.map f ▷ V =
        R.map (f ▷ F.obj V) ≫ (rightFormula a Y V).inv by
      apply (cancel_mono (rightFormula a Y V).hom).mp
      rw [assoc, rightFormula_natural_left, Iso.inv_hom_id_assoc, assoc,
        Iso.inv_hom_id, comp_id])
  let := a.isRightAdjoint
  exact epi_of_whiskerRight_dual k (R.map f) (R.map i)

/-- Finite colimits are preserved by the right adjoint, hence it is exact. -/
theorem IsDominant.rightAdjoint_preservesFiniteColimits : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := (adjunction_additive a).2
  let := dom.preservesEpis_rightAdjoint k a
  let := Functor.preservesHomology_of_preservesEpis_and_kernels R
  exact Functor.preservesFiniteColimits_of_preservesHomology R

/-- The same adjoint reflects coequalizers, including presentations by free objects. -/
theorem IsDominant.rightAdjoint_reflectsCoequalizers :
    ReflectsColimitsOfShape WalkingParallelPair R := by
  let := dom.faithful_rightAdjoint a
  let := dom.rightAdjoint_preservesFiniteColimits k a
  exact reflectsColimitsOfShape_of_reflectsIsomorphisms

end CatLib
