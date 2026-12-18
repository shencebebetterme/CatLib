/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:17:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPairGenerator

/-! # Rank-one generators of a category of module functors with exact source -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {A M W : Type*}
    [Category* A] [Category* M] [Category* W] [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [Abelian W] [Linear k W] [MonoidalLeftAction A W] [LinearModuleCategory A W k]

def orbit (J : ModuleFunctor A M W) (P : M) :
    (actionRightModuleFunctor (J.toFunctor.obj P) : ModuleFunctor A A W) ⟶
      (actionRightModuleFunctor P).comp J := by
  refine ⟨{ app X := μₗ J.toFunctor X P, naturality := fun _ _ f =>
    μₗ_naturality_left J.toFunctor f P },?_⟩
  intro X Y
  change (αₗ X Y _).inv ≫ μₗ J.toFunctor (X ⊗ Y) P =
    X ⊴ₗ μₗ J.toFunctor Y P ≫ μₗ J.toFunctor X (Y ⊙ₗ P) ≫ J.toFunctor.map (αₗ X Y P).inv
  apply (cancel_mono (J.toFunctor.map (αₗ X Y P).hom)).mp
  rw [Category.assoc,μₗ_associativity,Iso.inv_hom_id_assoc, Category.assoc,Category.assoc,
    ← J.toFunctor.map_comp,Iso.inv_hom_id,J.toFunctor.map_id,Category.comp_id]

variable {P : M} {K : RightExactModuleFunctor A M A k}
    (c : AdjunctionData (orbitModuleFunctor (C := A) k P) K)

abbrev generator (K : RightExactModuleFunctor A M A k) (Z : W) :=
  (precompose W K).obj (orbitModuleFunctor (C := A) k Z)

/-- The counit at a functor out of M is epic if P separates M.
There is no exactness requirement on the target module category. -/
def cover (G : RightExactModuleFunctor A M W k) :
    generator K (G.obj.toFunctor.obj P) ⟶ G :=
  ((c.precomposeAdjunction W).homEquiv _ G).symm (ObjectProperty.homMk (orbit G.obj P))

theorem cover_epi (sep : IsSeparator P) (G : RightExactModuleFunctor A M W k) :
    Epi (cover c G) := by
  constructor
  intro H a b eq
  let Y := orbitModuleFunctor (C := A) k (G.obj.toFunctor.obj P)
  have he := congrArg ((c.precomposeAdjunction W).homEquiv Y H) eq
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,cover,
    Equiv.apply_symm_apply] at he
  have h := congrArg (fun t : Y ⟶ (precompose W (orbitModuleFunctor (C := A) k P)).obj H =>
    t.hom.hom.app (𝟙_ A)) he
  have h1 : a.hom.hom.app ((𝟙_ A) ⊙ₗ P) = b.hom.hom.app ((𝟙_ A) ⊙ₗ P) :=
    (cancel_epi (μₗ G.obj.toFunctor (𝟙_ A) P)).mp h
  have gp : GeneratesByFiniteSums P := fun m => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k P m sep⟩
  let : PreservesFiniteColimits G.obj.toFunctor := G.property.1
  let : G.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply TensorPresentation.natTrans_ext P gp
  apply (cancel_epi (G.obj.toFunctor.map (λₗ[A] P).hom)).mp
  rw [a.hom.hom.naturality,b.hom.hom.naturality,h1]

end CatLib.MixedRankOne
