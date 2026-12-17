/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:54:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualInternalHom
public import CatLib.TensorCategory.Module.RankOneYoneda

/-! # Comparison of the two internal Homs (EGNO 7.12.28)

The last evaluation argument on page 161 avoids making any choice of
an algebra presenting the module category. Both sides, before evaluation
at Y, corepresent the same functor F ↦ Hom(Z,F(X)). The resulting
isomorphism belongs to the dual category, hence respects the C-action.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] {X : M} {H : RightExactModuleFunctor C M C k}
    (d : AdjunctionData (orbitModuleFunctor (C := C) k X) H) (Z : M)

/-- The rank-one functor is determined by the images of maps from Z. -/
def rankOneCorepresentableBy :
    (actionRight (DualModuleCategory C M k) X ⋙ coyoneda.obj (Opposite.op Z)).CorepresentableBy (rankOne H Z) where
  homEquiv {F} := rankOneHomEquiv d Z F
  homEquiv_comp b a := rankOneHomEquiv_naturality d Z a b

/-- The dual-category internal Hom exists, also when the endofunctor
category has a larger Hom universe than the original category. -/
def dualInternalHom [RigidCategory (DualModuleCategory C M k)] :
    ModuleInternalHom (DualModuleCategory C M k) Z X ((rankOne H Z)ᘁ) :=
  ModuleInternalHom.ofCorepresentableBy (rankOneCorepresentableBy d Z)

variable {Z} {K : (DualModuleCategory C M k)} (h : ModuleInternalHom (DualModuleCategory C M k) Z X K)

/-- The canonical isomorphism before evaluating at Y. Its components
are module natural transformations. -/
def rankOneIsoDual [RightRigidCategory (DualModuleCategory C M k)] [HasLeftDual K] :
    rankOne H Z ≅ (ᘁK : (DualModuleCategory C M k)) :=
  (rankOneCorepresentableBy d Z).uniqueUpToIso (ModuleInternalHom.dualCorepresentableBy h)

/-- Equation (7.39) as a commuting square of lineators. -/
theorem rankOneIsoDual_comm [RightRigidCategory (DualModuleCategory C M k)] [HasLeftDual K] (W : C) (Y : M) :
    W ⊴ₗ (rankOneIsoDual d h).hom.unmop.hom.hom.app Y ≫
      μₗ (ᘁK : (DualModuleCategory C M k)).unmop.obj.toFunctor W Y =
    μₗ (rankOne H Z).unmop.obj.toFunctor W Y ≫
      (rankOneIsoDual d h).hom.unmop.hom.hom.app (W ⊙ₗ Y) :=
  ((rankOneIsoDual d h).hom.unmop.hom.comm W Y).symm

/-- EGNO (7.37), for arbitrary choices of representing objects on each side. -/
def internalHomComparisonOfAdjunction [RightRigidCategory (DualModuleCategory C M k)] [HasLeftDual K]
    {Y : M} {U : C} (c : ModuleInternalHom C X Y U) :
    U ⊙ₗ Z ≅ (ᘁK : (DualModuleCategory C M k)) ⊙ₗ Y :=
  (actionRight C Z).mapIso (c.uniqueUpToIso (orbitRightInternalHom d Y)) ≪≫
    (actionRight (DualModuleCategory C M k) Y).mapIso (rankOneIsoDual d h)

variable (k) [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (exactM : IsExactModuleAction C M)

/-- Proposition 7.12.28. The internal Hom from X to Y acts on Z by
the dual of the internal Hom from Z to X in the dual category. -/
def internalHomComparison [RightRigidCategory (DualModuleCategory C M k)] [HasLeftDual K]
    {Y : M} {U : C} (c : ModuleInternalHom C X Y U) :
    U ⊙ₗ Z ≅ (ᘁK : (DualModuleCategory C M k)) ⊙ₗ Y :=
  internalHomComparisonOfAdjunction (orbitRightAdjointData k exactM X).2 h c

/-- Both internal Homs and (7.37) together. Rigidity of the dual category
comes from the two module adjoints, so no extra duality data is assumed. -/
theorem exists_internalHomComparison [FiniteAbelianCategory k M] (X Y Z : M) :
    letI := dualRigid k exactM
    ∃ (U : C) (K : (DualModuleCategory C M k)), Nonempty (ModuleInternalHom C X Y U) ∧
      Nonempty (ModuleInternalHom (DualModuleCategory C M k) Z X K) ∧ Nonempty (U ⊙ₗ Z ≅ (ᘁK : (DualModuleCategory C M k)) ⊙ₗ Y) := by
  let := dualRigid k exactM
  let q := orbitRightAdjointData k exactM X
  let c := orbitRightInternalHom q.2 Y
  let h := dualInternalHom q.2 Z
  suffices ∀ K, ModuleInternalHom (DualModuleCategory C M k) Z X K →
      Nonempty (q.1.obj.toFunctor.obj Y ⊙ₗ Z ≅ (ᘁK : DualModuleCategory C M k) ⊙ₗ Y) from
    ⟨_, _, ⟨c⟩, ⟨h⟩, this _ h⟩
  exact fun K hK => ⟨internalHomComparisonOfAdjunction q.2 hK c⟩

end CatLib.DualModuleCategory
