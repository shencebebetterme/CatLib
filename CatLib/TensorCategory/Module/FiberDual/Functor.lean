/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:25:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Action
public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.TensorCategory.DeligneMultiplication

/-! # From representations of the coordinate algebra to the dual category -/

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

def obj : D :=
  mop (⟨⟨act P V⟩,MultiringCategory.tensorLeft_rex k (space P V)⟩ :
    RightExactModuleFunctor C P.Vec P.Vec k)

omit [HasCoend (bifunctor (P.F ⋙ (ModuleCat.isFG k).ι))] [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))] in
theorem module_iff {R S : P.Vec ⥤ P.Vec} [R.LeftLinear C] [S.LeftLinear C] (t : R ⟶ S) :
    IsModuleNatTrans C t ↔
      ∀ (X : C) (m : P.Vec), t.app (X ⊙ₗ m) ≫ δₗ S X m = δₗ R X m ≫ X ⊴ₗ t.app m := by
  constructor
  · intro h X m
    apply (cancel_epi (μₗ R X m)).mp
    rw [μₗ_comp_δₗ_assoc,← Category.assoc,h,Category.assoc,μₗ_comp_δₗ,Category.comp_id]
  intro h X m
  apply (cancel_epi (δₗ R X m)).mp
  rw [δₗ_comp_μₗ_assoc,← Category.assoc,← h,Category.assoc,δₗ_comp_μₗ,Category.comp_id]

variable {V} {W : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι))}

def tensorMap (f : V.V ⟶ W.V) : act P V ⟶ act P W :=
  (curriedTensor (FGModuleCat k)).map (FGModuleCat.ofHom f.hom : space P V ⟶ space P W)

theorem tensorMap_linear (f : V ⟶ W) : IsModuleNatTrans C (tensorMap P (V := V) (W := W) f.hom) := by
  apply (module_iff P _).mpr
  intro X m
  apply slide_ext P V
  intro v x z
  change move (U) W X (raw P m) (f.hom.hom v ⊗ₜ[k] (x ⊗ₜ[k] z)) =
    (f.hom.hom.rTensor (raw P m)).lTensor ((U).obj X)
      (move (U) V X (raw P m) (v ⊗ₜ[k] (x ⊗ₜ[k] z)))
  simp only [move_basis (U) _ X (raw P m) (Module.finBasis k ((U).obj X)),map_sum,
    LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,f.comm]

def functor : FiniteModuleRep k (H) ⥤ (D) where
  obj := obj P
  map f := (ObjectProperty.homMk (ModuleFunctor.Hom.mk (tensorMap P f.hom)
    (tensorMap_linear P f))).mop
  map_id V := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedTensor (FGModuleCat k)).map_id (space P V)
  map_comp {V W Z} f g := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact (curriedTensor (FGModuleCat k)).map_comp
      (FGModuleCat.ofHom f.hom.hom : space P V ⟶ space P W)
      (FGModuleCat.ofHom g.hom.hom : space P W ⟶ space P Z)

end Dual
end CatLib.FiniteFiberFunctor
