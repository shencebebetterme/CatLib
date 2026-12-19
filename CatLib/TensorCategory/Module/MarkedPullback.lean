/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:54:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualTriangle

/-! # Pullback of dual endofunctors along an equivariant identity -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open RestrictAction
variable {B D N : Type*} [Category* B] [Category* D] [Category* N]
    [MonoidalCategory B] [MonoidalCategory D] [RightRigidCategory B]
    [s : MonoidalLeftAction B N] [MonoidalLeftAction D N]
    (H : B ⥤ D) [H.Monoidal]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) B _ _ s (action H N))
    (k : Type*) [Field k] [Abelian N] [Linear k N]

set_option quotPrecheck false
local notation "U" => iso s (action H N) z
local notation "d₀" => (show Comparison s from ⟨action H N,z⟩)

/-- Restriction of dual endofunctors with a specified comparison of actions. -/
def pull : DualModuleCategory D N k ⥤ DualModuleCategory B N k :=
  dualTensorFunctor k H N ⋙ reversedFunctor (mapExact (d₀) k)

instance pull_monoidal : (pull H z k).Monoidal := by
  unfold pull
  infer_instance

theorem pull_equivalence [H.IsEquivalence] : (pull H z k).IsEquivalence := by
  let L := comparisonEquivalence (d₀) k
  let := action H N
  let := restrictionExact_isEquivalence H N N k
  let V := (restrictionExact H N N k).asEquivalence.trans L
  exact (inferInstance : (reversedEquivalence V).functor.IsEquivalence)

@[reassoc] theorem pull_map (P : DualModuleCategory D N k) (X : B) (n : N) :
    (U X (P.unmop.obj.toFunctor.obj n)).hom ≫
      μₗ ((pull H z k).obj P).unmop.obj.toFunctor X n =
    μₗ P.unmop.obj.toFunctor (H.obj X) n ≫ P.unmop.obj.toFunctor.map (U X n).hom := by
  have w := change_map s (action H N) z ((dualTensorFunctor k H N).obj P).unmop.obj X n
  erw [w,Iso.hom_inv_id_assoc]
  rfl

omit [RightRigidCategory B] [Abelian N] in
@[reassoc] theorem iso_naturality (X : B) {m n : N} (f : m ⟶ n) :
    (U X m).hom ≫ X ⊴ₗ f = H.obj X ⊴ₗ f ≫ (U X n).hom :=
  (@μₗ_naturality_right N N _ _ (𝟭 N) B _ _ s (action H N)
    (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ B _ _ s (action H N) z) X m n f).symm

end CatLib.IdentityLineator
