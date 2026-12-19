/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:55:54 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TransposeRestriction

/-! # Biduality along an equivariant identity -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RestrictAction
open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {A D M : Type*}
    [Category.{v} A] [Category.{v} D] [Category.{v} M]
    [FiniteTensorCategory k A] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [s : MonoidalLeftAction A M] [LinearModuleCategory A M k]
    (a : DualModel k A M D) (nz : ∃ m : M, ¬ IsZero m)
open IdentityLineator
variable [t : MonoidalLeftAction D M] [LinearModuleCategory D M k]
    (z : @Functor.LeftLinear M M _ _ (𝟭 M) D _ _ t a.evalAction)
set_option quotPrecheck false
local notation "U" => iso t a.evalAction z

/-- Reconstruct the dual model over a prescribed action instead of
strict evaluation. -/
def transposeAlong (nz : ∃ m : M, ¬ IsZero m) : DualModel k D M A := by
  let := a.monoidal
  let := doubleDualIsEquivalenceOfFaithful k (faithful_of_nonzero (C := A) k nz)
  let := pull_equivalence a.equiv.functor z k
  let F := doubleDualAction k A M ⋙ pull a.equiv.functor z k
  let : F.Additive := F.additive_of_preserves_binary_products
  refine ⟨F.asEquivalence,(inferInstance : F.Monoidal),(inferInstance : F.Additive),?_⟩
  constructor
  intro X Y g w
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (actionRight A m).map_smul w g

@[reassoc] theorem transposeAlong_map (c : A) (d : D) (m : M) :
    (U d (c ⊙ₗ m)).hom ≫
      μₗ (((a.transposeAlong z nz).equiv.functor.obj c).unmop.obj.toFunctor) d m =
    δₗ (a.equiv.functor.obj d).unmop.obj.toFunctor c m ≫ c ⊴ₗ (U d m).hom := by
  let := a.monoidal
  exact pull_map a.equiv.functor z k ((doubleDualAction k A M).obj c) d m

end CatLib.RelativeSequence.DualModel
