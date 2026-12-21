/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:36:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationExtension
public import CatLib.TensorCategory.Module.DoubleDualOrbit
public import CatLib.CategoryTheory.Abelian.FiniteQuasiFrobenius
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # One-sided exactness from two inverse pairings

For a right exact C-module endofunctor F of M, the second inverse
pairing identifies n ⊠ F(−) with n ⊠ (− · Z) for a single object Z.
Testing with the first pairing reflects preservation of monomorphisms.
This applies to left adjoints of orbits followed by a faithful orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D M N : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [LinearModuleCategory C M k]
    [b : BimoduleCategory C D M] [d : BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,u} k C D M N)
namespace InverseBimoduleCategories

include p

/-- Every right exact module endofunctor of an invertible bimodule preserves monos. -/
theorem preserves_monos (F : RightExactModuleFunctor C M M k) :
    F.obj.toFunctor.PreservesMonomorphisms := by
  obtain ⟨m,n,h⟩ := p.nonzero_pair
  obtain ⟨Z,t⟩ := p.slice_translation F
  obtain ⟨e⟩ := t n
  obtain ⟨H,⟨j⟩⟩ := p.slice_test m n
  let A := p.right.tensor.obj.second n
  let X := p.left.tensor.obj.toFunctor.obj (m,n)
  let R := MonoidalRightAction.actionRight M Z
  let : (actionLeft M X).Faithful := faithful_action_of_nonzero (k := k) h
  let : PreservesFiniteLimits (actionLeft M X) := (actionLeft_exact X).1
  let : PreservesFiniteLimits R := (actionLeft_exact (M := M) (mop Z)).1
  let a : F.obj.toFunctor ⋙ actionLeft M X ≅ R ⋙ actionLeft M X :=
    Functor.isoWhiskerLeft F.obj.toFunctor j.symm ≪≫
    (Functor.associator F.obj.toFunctor A H).symm ≪≫
    Functor.isoWhiskerRight e H ≪≫ Functor.associator R A H ≪≫ Functor.isoWhiskerLeft R j
  let := Functor.PreservesMonomorphisms.of_iso a.symm
  exact ⟨fun f _ => (actionLeft M X).mono_of_mono_map
    ((F.obj.toFunctor ⋙ actionLeft M X).map_mono f)⟩

end InverseBimoduleCategories

section
variable (k) (h : ∀ F : RightExactModuleFunctor C M M k, F.obj.toFunctor.PreservesMonomorphisms)
include h

/-- It suffices to test right exact module endofunctors. The orbit of a nonzero
object detects whether the left module adjoint of that orbit preserves monos. -/
theorem injective_translate_of_rex (P : C) [Projective P] (m : M) : Injective (P ⊙ₗ m) := by
  by_cases z : IsZero m
  · exact ((actionLeft M P).map_isZero z).injective
  let := RingCategory.simpleUnit (C := C) k
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C m).Faithful :=
    faithful_of_detects_zero (actionRight C m) (actionRight_detects_zero (C := C) m z)
  let B := orbitLeftAdjoint (C := C) k m
  let F := (RightExactModuleFunctor.postcompose M (orbitModuleFunctor (C := C) k m)).obj B
  let := h F
  let : B.obj.toFunctor.PreservesMonomorphisms :=
    ⟨fun f _ => (actionRight C m).mono_of_mono_map (F.obj.toFunctor.map_mono f)⟩
  exact (orbitAdjunction k m).map_injective P (injective_of_projective P)

/-- A right exact version of the module exactness criterion for a finite module. -/
theorem exact_left_of_rex [FiniteAbelianCategory k M] : IsExactModuleAction C M := by
  have inj (X : M) (hX : Projective X) : Injective X := by
    let P := Projective.over (𝟙_ C)
    let q := (actionRight C X).map (Projective.π (𝟙_ C)) ≫ (λₗ[C] X).hom
    let : Epi q := epi_comp _ _
    let r : Retract X (P ⊙ₗ X) := ⟨Projective.factorThru (𝟙 X) q,q,Projective.factorThru_comp _ _⟩
    let := injective_translate_of_rex k h P X
    exact r.injective
  intro X hX a
  let := injective_translate_of_rex k h X a
  exact FiniteAbelianCategory.projective_of_injective k inj _
end

include p in
/-- Invertibility implies one-sided exactness for finite module categories. -/
theorem InverseBimoduleCategories.exact_left [FiniteAbelianCategory k M] :
    IsExactModuleAction C M := exact_left_of_rex k p.preserves_monos

end CatLib
