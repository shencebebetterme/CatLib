/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:38:22 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Crossing
public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructHexagon

/-! # From a colinear crossing to the Drinfeld center (EGNO 7.15.3)

Colinearity is the only input beyond the algebra action. The inverse,
naturality and hexagon follow from the corresponding vector-space
identities. Mathlib uses the opposite direction for a half-braiding,
so the supplied crossing is the inverse of its structure isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H]

section
variable [Bialgebra k H]

/-- Test two maps out of a tensor product of comodules on pure tensors. -/
theorem tensor_hom_ext {X Y W : FiniteRightComodule k H} {f g : X ⊗ Y ⟶ W}
    (h : ∀ (x : X.obj) (y : Y.obj),
      linear f ((tensorEquiv X Y).symm (x ⊗ₜ[k] y)) =
        linear g ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) : f = g := by
  have e : linear f ∘ₗ (tensorEquiv X Y).symm.toLinearMap =
      linear g ∘ₗ (tensorEquiv X Y).symm.toLinearMap := TensorProduct.ext' h
  apply FiniteRightComodule.hom_ext
  intro t
  obtain ⟨t, rfl⟩ := (tensorEquiv X Y).symm.surjective t
  exact LinearMap.congr_fun e t

variable (Z : FiniteRightComodule k H) (ρ : H →ₐ[k] Module.End k Z.obj) (g : ∀ X : FiniteRightComodule k H, X ⊗ Z ⟶ Z ⊗ X)
    (hg : ∀ (X : FiniteRightComodule k H) (x : X.obj) (z : Z.obj),
      tensorEquiv Z X (linear (g X) ((tensorEquiv X Z).symm (x ⊗ₜ[k] z))) =
        actionTensor k H ρ.toLinearMap z (X.coaction.coact x))
include hg

/-- The given lift has the expected underlying linear map on arbitrary vectors. -/
theorem liftedCrossing_apply (X : FiniteRightComodule k H) (t : X.obj ⊗[k] Z.obj) :
    tensorEquiv Z X (linear (g X) ((tensorEquiv X Z).symm t)) =
      crossing k H ρ X t := by
  induction t with
  | tmul x z => rw [crossing_tmul, hg]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Naturality of the lifted crossing in the comodule. -/
theorem liftedCrossing_naturality {X Y : FiniteRightComodule k H} (f : X ⟶ Y) :
    (f ▷ Z) ≫ g Y = g X ≫ Z ◁ f := by
  apply tensor_hom_ext k H
  intro x z
  apply (tensorEquiv Z Y).injective
  change tensorEquiv Z Y (linear (g Y) ((tensorEquiv Y Z).symm (linear f x ⊗ₜ[k] z))) =
    (linear f).lTensor Z.obj (tensorEquiv Z X
      (linear (g X) ((tensorEquiv X Z).symm (x ⊗ₜ[k] z))))
  rw [liftedCrossing_apply k H Z ρ g hg, liftedCrossing_apply k H Z ρ g hg,
    crossing_naturality]

/-- Transport the last three maps of the hexagon through the tensor comparisons. -/
private theorem liftedCrossing_tail (X Y : FiniteRightComodule k H) (x : X.obj) (t : (Z ⊗ Y).obj) :
    tensorEquiv Z (X ⊗ Y) (linear ((α_ X Z Y).inv ≫ g X ▷ Y ≫ (α_ Z X Y).hom)
      ((tensorEquiv X (Z ⊗ Y)).symm (x ⊗ₜ[k] t))) =
      (tensorEquiv X Y).symm.toLinearMap.lTensor Z.obj
        (TensorProduct.assoc k Z.obj X.obj Y.obj
          ((crossing k H ρ X).rTensor Y.obj
            ((TensorProduct.assoc k X.obj Z.obj Y.obj).symm
              (x ⊗ₜ[k] tensorEquiv Z Y t)))) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv Z Y).symm.surjective t
  rw [LinearEquiv.apply_symm_apply]
  induction t with
  | tmul w y =>
    change tensorEquiv Z (X ⊗ Y) (linear (g X ▷ Y ≫ (α_ Z X Y).hom)
      (linear (α_ X Z Y).inv ((tensorEquiv X (Z ⊗ Y)).symm
        (x ⊗ₜ[k] (tensorEquiv Z Y).symm (w ⊗ₜ[k] y))))) = _
    rw [assoc_inv_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      ← liftedCrossing_apply k H Z ρ g hg]
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]

/-- The comodule hexagon for the original direction of the crossing. -/
theorem liftedCrossing_hexagon (X Y : FiniteRightComodule k H) :
    g (X ⊗ Y) =
      (α_ X Y Z).hom ≫ X ◁ g Y ≫ (α_ X Z Y).inv ≫ g X ▷ Y ≫ (α_ Z X Y).hom := by
  apply tensor_hom_ext k H
  intro t z
  obtain ⟨t, rfl⟩ := (tensorEquiv X Y).symm.surjective t
  induction t with
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  | tmul x y =>
    apply (tensorEquiv Z (X ⊗ Y)).injective
    rw [liftedCrossing_apply k H Z ρ g hg, crossing_tensor,
      ← liftedCrossing_apply k H Z ρ g hg Y]
    exact (liftedCrossing_tail k H Z ρ g hg X Y x
      (linear (g Y) ((tensorEquiv Y Z).symm (y ⊗ₜ[k] z)))).symm

end

section
variable [HopfAlgebra k H]
variable (Z : FiniteRightComodule k H) (ρ : H →ₐ[k] Module.End k Z.obj) (g : ∀ X : FiniteRightComodule k H, X ⊗ Z ⟶ Z ⊗ X)
    (hg : ∀ (X : FiniteRightComodule k H) (x : X.obj) (z : Z.obj),
      tensorEquiv Z X (linear (g X) ((tensorEquiv X Z).symm (x ⊗ₜ[k] z))) =
        actionTensor k H ρ.toLinearMap z (X.coaction.coact x))
include hg

/-- Invertibility follows by forgetting the coaction. -/
theorem liftedCrossing_isIso (X : FiniteRightComodule k H) : IsIso (g X) := by
  let e := (tensorEquiv X Z).trans ((crossingEquiv k H ρ X).trans (tensorEquiv Z X).symm)
  have he : linear (g X) = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨t, rfl⟩ := (tensorEquiv X Z).symm.surjective x
    apply (tensorEquiv Z X).injective
    change _ = tensorEquiv Z X ((tensorEquiv Z X).symm
      (crossing k H ρ X (tensorEquiv X Z ((tensorEquiv X Z).symm t))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact liftedCrossing_apply k H Z ρ g hg X t
  have : IsIso ((FiniteRightComodule.forget k H).map (g X)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (linear (g X))
    rw [he]
    exact e.bijective
  exact isIso_of_reflects_iso (g X) (FiniteRightComodule.forget k H)

/-- A colinear family of crossings from an algebra action gives a half-braiding. -/
def halfBraidingOfAction : HalfBraiding Z := by
  letI := liftedCrossing_isIso k H Z ρ g hg
  let G (X : FiniteRightComodule k H) : X ⊗ Z ≅ Z ⊗ X := asIso (g X)
  refine { β := fun X => (G X).symm, monoidal := ?_, naturality := ?_ }
  · intro X Y
    have e : G (X ⊗ Y) = α_ X Y Z ≪≫ whiskerLeftIso X (G Y) ≪≫ (α_ X Z Y).symm ≪≫
        whiskerRightIso (G X) Y ≪≫ α_ Z X Y := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      exact liftedCrossing_hexagon k H Z ρ g hg X Y
    rw [e]
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.assoc]
  · intro X Y f
    have e : f ▷ Z ≫ (G Y).hom = (G X).hom ≫ Z ◁ f :=
      liftedCrossing_naturality k H Z ρ g hg f
    simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]

@[simp] theorem halfBraidingOfAction_inv (X : FiniteRightComodule k H) :
    ((halfBraidingOfAction k H Z ρ g hg).β X).inv = g X := rfl

end
end CatLib.YetterDrinfeld
