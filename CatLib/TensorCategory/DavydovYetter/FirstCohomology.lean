/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:54:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Derivation
public import CatLib.TensorCategory.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Derivations and first cohomology

Scalar endomorphisms of the tensor unit have zero coboundary.
The condition on the unit is important for a multitensor target.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [LeftRigidCategory C] [TensorCategory k D]
  {F : C ⥤ D} [F.Monoidal] (p : HopfDouble.Relative F)

local notation "J" => 𝟙_ (RelativeCenter F)

theorem trivial_d_zero : d k p (J) (J) 0 = 0 := by
  ext t : 2
  let b : term k (J) (J) 0 := ⟨fun _ => (λ_ _).inv, True.intro⟩
  have hb : d k p (J) (J) 0 b = 0 := by
    apply Subtype.ext
    rw [d_apply]
    funext w
    change differential (J) (J) b.val w = 0
    simp only [differential, prepend, remaining, unit_cross, b, product]
    apply sub_eq_zero.mpr
    monoidal
  obtain ⟨r, hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := D)).surjective
    (End.of (t.val PUnit.unit ≫ (λ_ (𝟙_ D)).hom))
  replace hr := congrArg End.asHom hr
  change r • 𝟙 (𝟙_ D) = t.val PUnit.unit ≫ (λ_ _).hom at hr
  have h : t = r • b := by
    apply Subtype.ext
    funext w
    cases w
    change t.val PUnit.unit = r • (λ_ (𝟙_ D)).inv
    erw [← cancel_mono (λ_ _).hom, hr.symm, Linear.smul_comp, Iso.inv_hom_id]
    rfl
  rw [h, map_smul, hb, smul_zero]
  rfl

theorem trivial_class_bijective : Function.Bijective (classOf k p (J) (J) 1) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, classOf_surjective k p (J) (J) 1⟩
  intro f hf
  obtain ⟨b, hb⟩ := (CochainOf.succ_classOf_eq_zero _ (square k p (J) (J)) 0 f).mp hf
  rw [trivial_d_zero] at hb
  exact Subtype.ext hb.symm

/-- FGS Remark 4.9, as an isomorphism of vector spaces. -/
def derivationCohomologyEquiv : LinearMap.ker (d₁ F k) ≃ₗ[k]
    (complex k p (J) (J)).homology 1 :=
  (derivationEquiv k p).trans (LinearEquiv.ofBijective _ (trivial_class_bijective k p))

end CatLib.DavydovYetter.Bar
