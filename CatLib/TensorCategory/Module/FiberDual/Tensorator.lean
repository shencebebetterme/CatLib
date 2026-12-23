/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:26:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Functor

/-! # The tensor comparison for the action of modules over the coend -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFiberFunctor
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open MatrixCoefficient Functor.LaxMonoidal Functor.OplaxLeftLinear
open scoped TensorProduct MonoidalLeftAction CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (P : FiniteFiberFunctor k C)

namespace Dual
set_option quotPrecheck false
local notation "U" => P.F ⋙ (ModuleCat.isFG k).ι
variable [HasCoend (bifunctor (P.F ⋙ (ModuleCat.isFG k).ι))]
attribute [local instance] finite
local notation "H" => Coend (U)
variable [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))]
    (V : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι)))
local notation "D" => DualModuleCategory C P.Vec k
open Functor.LaxLeftLinear Functor.LeftLinear
attribute [local instance] linear
attribute [local instance] endofunctorMonoidalCategory

def liftIso {X Y : D} (e : X.unmop.obj.toFunctor ≅ Y.unmop.obj.toFunctor)
    (h : IsModuleNatTrans C e.hom) : X ≅ Y :=
  (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := X.unmop.obj)
    (G := Y.unmop.obj) e h (IsModuleNatTrans.inv e h))).mop

omit [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))] in
theorem move_one (X : C) (m : P.Vec) (r : k) (x : (U).obj X) (z : raw P m) :
    move (U) (FiniteModuleRep.unit k (H)) X (raw P m) (r ⊗ₜ[k] (x ⊗ₜ[k] z)) =
      x ⊗ₜ[k] (r ⊗ₜ[k] z) := by
  let b := Module.finBasis k ((U).obj X)
  rw [move_basis (U) _ _ _ b]
  have e := congrArg (fun y : (U).obj X => y ⊗ₜ[k] (r ⊗ₜ[k] z)) (b.sum_repr x)
  simp only [FiniteModuleRep.unit_ρ_apply,counit_coeff]
  rw [← e,TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.smul_tmul,TensorProduct.smul_tmul' (b.repr x i) r z]
  rfl

def unitIso : (functor P).obj (𝟙_ _) ≅ 𝟙_ (D) := by
  let e : (act P (𝟙_ _)) ≅ 𝟭 P.Vec := actionUnitNatIso (FGModuleCat k) (FGModuleCat k)
  refine liftIso P e ((module_iff P _).mpr ?_)
  intro X m
  apply slide_ext P (𝟙_ _)
  intro r x z
  change (TensorProduct.lid k _ : k ⊗[k] ((U).obj X ⊗[k] raw P m) ≃ₗ[k] _)
      (r ⊗ₜ[k] (x ⊗ₜ[k] z)) =
    (TensorProduct.lid k (raw P m)).toLinearMap.lTensor ((U).obj X)
      (move (U) (FiniteModuleRep.unit k (H)) X (raw P m) (r ⊗ₜ[k] (x ⊗ₜ[k] z)))
  rw [move_one,LinearMap.lTensor_tmul,TensorProduct.lid_tmul]
  exact (TensorProduct.tmul_smul _ _ _).symm

variable (W : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι)))

def tensorIso : (functor P).obj (V ⊗ W) ≅ (functor P).obj V ⊗ (functor P).obj W := by
  let e := (Functor.Monoidal.μIso (curriedActionMop (FGModuleCat k) (FGModuleCat k))
    (space P V) (space P W)).unmop.symm
  refine liftIso P e ((module_iff P _).mpr ?_)
  intro X m
  apply slide_ext P (V ⊗ W)
  intro t x z
  change (move (U) V X (W.V ⊗[k] raw P m) ∘ₗ
    (move (U) W X (raw P m)).lTensor V.V ∘ₗ
      (TensorProduct.assoc k V.V W.V ((U).obj X ⊗[k] raw P m)).toLinearMap)
        (t ⊗ₜ[k] (x ⊗ₜ[k] z)) =
    ((TensorProduct.assoc k V.V W.V (raw P m)).toLinearMap.lTensor ((U).obj X) ∘ₗ
      move (U) (V ⊗ W) X (raw P m)) (t ⊗ₜ[k] (x ⊗ₜ[k] z))
  induction (show V.V ⊗[k] W.V from t) using TensorProduct.inductionOn with
  | tmul v w => exact (move_product (U) V X (raw P m) W v w x z).symm
  | add _ _ a b => simp only [TensorProduct.add_tmul,map_add,a,b]

instance monoidal : (functor P).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (unitIso P).symm
  μIso := fun V W => (tensorIso P V W).symm
  μIso_hom_natural_left := by
    intro X Y f Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_left (curriedActionMop (FGModuleCat k) (FGModuleCat k)) (FGModuleCat.ofHom f.hom.hom : space P X ⟶ space P Y) (space P Z))
  μIso_hom_natural_right := by
    intro X Y Z f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_right (curriedActionMop (FGModuleCat k) (FGModuleCat k)) (space P Z) (FGModuleCat.ofHom f.hom.hom : space P X ⟶ space P Y))
  associativity := by
    intro X Y Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.associativity (curriedActionMop (FGModuleCat k) (FGModuleCat k)) (space P X) (space P Y) (space P Z))
  left_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.left_unitality (curriedActionMop (FGModuleCat k) (FGModuleCat k)) (space P X))
  right_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.right_unitality (curriedActionMop (FGModuleCat k) (FGModuleCat k)) (space P X)) }

end Dual
end CatLib.FiniteFiberFunctor
