/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:50:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualDensity
public import CatLib.TensorCategory.Module.DoubleDualOrbit

/-! # Yoneda for rank-one module endofunctors (EGNO 7.12.28)

Write `O_X` for the orbit functor and `H` for its right module adjoint
`[X,−]`. A transformation from `[X,−] ⊙ Z` to a module endofunctor `F`
has a mate from `O_Z` to `O_X ⋙ F`. A module transformation out of the
regular module category is determined by evaluation at the tensor unit.
This gives a natural bijection with morphisms `Z ⟶ F(X)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
    {X : M} {H : RightExactModuleFunctor C M C k}
    (d : AdjunctionData (orbitModuleFunctor (C := C) k X) H) (Z : M)

local notation "D" => DualModuleCategory C M k
local notation "O" => orbitModuleFunctor (C := C) k

/-- Each value of the right adjoint represents the corresponding internal Hom. -/
def orbitRightInternalHom (Y : M) : ModuleInternalHom C X Y (H.obj.toFunctor.obj Y) :=
  d.adj.representableBy Y

/-- Pass to the mate under precomposition with the orbit adjunction. -/
def rankOneMate (F : D) :
    (rankOne H Z ⟶ F) ≃ (O Z ⟶ (precompose M (O X)).obj F.unmop) :=
  Equiv.trans
    (show (rankOne H Z ⟶ F) ≃ ((precompose M H).obj (O Z) ⟶ F.unmop) from
      ⟨fun a => a.unmop, fun b => b.mop, fun _ => rfl, fun _ => rfl⟩)
    ((d.precomposeAdjunction M).homEquiv (O Z) F.unmop)

theorem rankOneMate_naturality {F G : D} (a : rankOne H Z ⟶ F) (b : F ⟶ G) :
    rankOneMate d Z G (a ≫ b) =
      rankOneMate d Z F a ≫ (precompose M (O X)).map b.unmop :=
  (d.precomposeAdjunction M).homEquiv_naturality_right
    (X := O Z) (Y := F.unmop) (Y' := G.unmop) a.unmop b.unmop

/-- The rank-one module endofunctor `[X,−] ⊙ Z` represents evaluation
at `X` followed by taking morphisms from `Z`. -/
def rankOneHomEquiv (F : D) :
    (rankOne H Z ⟶ F) ≃ (Z ⟶ F.unmop.obj.toFunctor.obj X) :=
  (rankOneMate d Z F).trans <|
    (RightExactModuleFunctor.regularEquivalence k C M).fullyFaithfulFunctor.homEquiv.trans <|
      (λₗ[C] Z).homCongr (F.unmop.obj.toFunctor.mapIso (λₗ[C] X))

theorem rankOneHomEquiv_apply (F : D) (a : rankOne H Z ⟶ F) :
    rankOneHomEquiv d Z F a = (λₗ[C] Z).inv ≫
      (rankOneMate d Z F a).hom.hom.app (𝟙_ C) ≫
        F.unmop.obj.toFunctor.map (λₗ[C] X).hom := rfl

/-- Naturality in the target endofunctor, with postcomposition on both sides. -/
theorem rankOneHomEquiv_naturality {F G : D} (a : rankOne H Z ⟶ F) (b : F ⟶ G) :
    rankOneHomEquiv d Z G (a ≫ b) = rankOneHomEquiv d Z F a ≫ b.unmop.hom.hom.app X := by
  rw [rankOneHomEquiv_apply, rankOneHomEquiv_apply, rankOneMate_naturality]
  change (λₗ[C] Z).inv ≫
    ((rankOneMate d Z F a).hom.hom.app (𝟙_ C) ≫ b.unmop.hom.hom.app ((𝟙_ C) ⊙ₗ X)) ≫ _ = _
  simp only [Category.assoc, b.unmop.hom.hom.naturality]
  rfl

/-- Inverse naturality constructs the map to a composite by postcomposition. -/
theorem rankOneHomEquiv_symm_naturality {F G : D} (a : Z ⟶ F.unmop.obj.toFunctor.obj X)
    (b : F ⟶ G) :
    (rankOneHomEquiv d Z G).symm (a ≫ b.unmop.hom.hom.app X) =
      (rankOneHomEquiv d Z F).symm a ≫ b := by
  apply (rankOneHomEquiv d Z G).injective
  rw [Equiv.apply_symm_apply, rankOneHomEquiv_naturality, Equiv.apply_symm_apply]

variable (k) [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C]

/-- In the finite exact setting a right module adjoint of each orbit functor
exists and is itself right exact. -/
def orbitRightAdjointData (exactM : IsExactModuleAction C M) (X : M) :
    Σ H : RightExactModuleFunctor C M C k, AdjunctionData (O X) H := by
  let := regularLinearModuleCategory k (C := C)
  exact rightAdjointData (O X) exactM

end CatLib.DualModuleCategory
