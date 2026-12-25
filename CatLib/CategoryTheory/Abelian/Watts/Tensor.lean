/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:59:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Transpose
public import Mathlib.CategoryTheory.Adjunction.Unique


/-! # Watts's direct-sum criterion in both directions

An R-action in an abelian category defines a tensor product functor
whenever the corresponding Hom functor has a left adjoint. For module
categories over an arbitrary second ring this always holds.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Abelian C]

open ModuleEilenbergWatts
variable {F : ModuleCat.{u} R ⥤ C}

/-- Right exactness and commutation with arbitrary direct sums. -/
def Cocontinuous (G : ModuleCat.{u} R ⥤ C) : Prop :=
  PreservesFiniteColimits G ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G

theorem Cocontinuous.additive (h : Cocontinuous F) : F.Additive := by
  apply rightExactFunctor_le_additiveFunctor _ _ F
  rw [rightExactFunctor_iff]
  exact h.1

omit [Abelian C] in
/-- All three conditions, including the adjoint formulation, are intrinsic. -/
theorem left_iff (G : ModuleCat.{u} R ⥤ C) : G.IsLeftAdjoint ↔ Cocontinuous G := by
  constructor
  · intro h
    exact ⟨inferInstance,fun _ => inferInstance⟩
  · rintro ⟨h,h'⟩
    have := preservesColimits_of_preservesCoequalizers_and_coproducts G
    exact isLeftAdjoint_of_preservesColimits_of_isSeparating.{u} (ModuleCat.isSeparator R) G

/-- The direct-sum criterion is necessary and sufficient, with arbitrary
abelian target. Additivity follows from right exactness. -/
theorem tensor_iff (G : ModuleCat.{u} R ⥤ C) :
    Nonempty (TensorPresentation (regular R) G) ↔ Cocontinuous G := by
  constructor
  · rintro ⟨T⟩
    exact (left_iff G).mp (tensorAdjunction T).isLeftAdjoint
  · intro h
    have := h.additive
    obtain ⟨h,h'⟩ := h
    exact ⟨ofRightExact G⟩

variable [HasLimits C] [WellPowered.{u} C] [HasCoseparator C]
  (B : C) (ρ : R →+* (End B)ᵐᵒᵖ)

/-- Tensor on the left by the right R-object B. -/
def tensor : ModuleCat.{u} R ⥤ C :=
  have := (right_iff _).mpr (homFrom_continuous B ρ)
  (homFrom B ρ).leftAdjoint

def tensorHom : tensor B ρ ⊣ homFrom B ρ :=
  have := (right_iff _).mpr (homFrom_continuous B ρ)
  Adjunction.ofIsRightAdjoint (homFrom B ρ)

theorem tensor_cocontinuous : Cocontinuous (tensor B ρ) :=
  (left_iff _).mp (tensorHom B ρ).isLeftAdjoint

/-- A comparison respecting the tensor adjunctions, independent of
the choices made to construct tensor products. -/
def tensorComparison (T : TensorPresentation (regular R) F) :
    F ≅ tensor T.V (tensorAction T) :=
  (tensorAdjunction T).leftAdjointUniq (tensorHom T.V (tensorAction T))

/-- The direct-sum condition, with an isomorphism of functors. -/
theorem exists_tensor_iff (G : ModuleCat.{u} R ⥤ C) :
    Cocontinuous G ↔ ∃ (V : C) (σ : R →+* (End V)ᵐᵒᵖ), Nonempty (G ≅ tensor V σ) := by
  constructor
  · intro h
    obtain ⟨T⟩ := (tensor_iff G).mpr h
    exact ⟨_,_,⟨tensorComparison T⟩⟩
  · rintro ⟨V,σ,⟨e⟩⟩
    have := (tensorHom V σ).isLeftAdjoint
    exact (left_iff G).mp (Functor.isLeftAdjoint_of_iso e.symm)

/-- Watts's natural isomorphism for the canonical coefficient. -/
def tensorIso (G : ModuleCat.{u} R ⥤ C) [G.Additive] [PreservesFiniteColimits G]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] :
    G ≅ tensor (G.obj (regular R)) (rightAction G) :=
  tensorComparison (ofRightExact G)

/-- Pure tensors as maps on the coefficient. For module targets apply
this morphism to v to obtain v ⊗ x. -/
def pureTensor (X : ModuleCat.{u} R) : X →+ (B ⟶ (tensor B ρ).obj X) :=
  ((tensorHom B ρ).unit.app X).hom.toAddMonoidHom

theorem balanced (X : ModuleCat.{u} R) (a : R) (x : X) :
    pureTensor B ρ X (a • x) = (ρ a).unop.asHom ≫ pureTensor B ρ X x :=
  map_smul ((tensorHom B ρ).unit.app X).hom a x

theorem natural {X Y : ModuleCat.{u} R} (f : X ⟶ Y) (x : X) :
    pureTensor B ρ Y (f x) = pureTensor B ρ X x ≫ (tensor B ρ).map f :=
  congrArg (fun t => (ModuleCat.Hom.hom t) x) ((tensorHom B ρ).unit.naturality f)

theorem tensorComparison_pure (T : TensorPresentation (regular R) F)
    (X : ModuleCat.{u} R) (x : X) :
    T.pair X (element x) ≫ (tensorComparison T).hom.app X =
      pureTensor T.V (tensorAction T) X x := by
  have h := (tensorAdjunction T).homEquiv_leftAdjointUniq_hom_app (tensorHom T.V (tensorAction T)) X
  rw [tensorAdjunction_apply] at h
  exact congrArg (fun t => (ModuleCat.Hom.hom t) x) h

theorem tensorIso_pure (G : ModuleCat.{u} R ⥤ C) [G.Additive] [PreservesFiniteColimits G]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] (X : ModuleCat.{u} R) (x : X) :
    G.map (element x) ≫ (tensorIso G).hom.app X =
      pureTensor (G.obj (regular R)) (rightAction G) X x :=
  tensorComparison_pure (ofRightExact G) X x

end CatLib.Watts
