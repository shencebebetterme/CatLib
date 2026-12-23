/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:23:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Lineator
public import CatLib.TensorCategory.Module.FiberVec
public import CatLib.TensorCategory.Module.RigidLineator

/-! # A module over the commutative coend acts by a module endofunctor -/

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
local notation "H" => Coend (U)
variable [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))]
    (V : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι)))

local instance finite (X : C) : FiniteDimensional k ((U).obj X) := (P.F.obj X).property

abbrev raw (m : P.Vec) : FGModuleCat k := m

abbrev space : FGModuleCat k := FGModuleCat.of k V.V

def act : P.Vec ⥤ P.Vec := (tensorLeft (space P V) : FGModuleCat k ⥤ FGModuleCat k)

def slide (X : C) (m : P.Vec) :
    (act P V).obj (X ⊙ₗ m) ⟶ X ⊙ₗ (act P V).obj m :=
  FGModuleCat.ofHom (move (U) V X (raw P m))

omit [IsMulCommutative (Coend (P.F ⋙ (ModuleCat.isFG k).ι))] in
theorem slide_ext {X : C} {m n : P.Vec}
    {f g : (act P V).obj (X ⊙ₗ m) ⟶ n}
    (h : ∀ (v : V.V) (x : (U).obj X) (z : raw P m),
      (show V.V ⊗[k] ((U).obj X ⊗[k] raw P m) →ₗ[k] raw P n from
        (show raw P ((act P V).obj (X ⊙ₗ m)) ⟶ raw P n from f).hom.hom) (v ⊗ₜ[k] (x ⊗ₜ[k] z)) =
      (show V.V ⊗[k] ((U).obj X ⊗[k] raw P m) →ₗ[k] raw P n from
        (show raw P ((act P V).obj (X ⊙ₗ m)) ⟶ raw P n from g).hom.hom) (v ⊗ₜ[k] (x ⊗ₜ[k] z))) : f = g := by
  apply (ModuleCat.isFG k).ι.map_injective (X := raw P ((act P V).obj (X ⊙ₗ m))) (Y := raw P n)
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v t
  induction t using TensorProduct.inductionOn with
  | tmul x z => exact h v x z
  | add _ _ a b => simp only [TensorProduct.tmul_add,map_add,a,b]

@[instance_reducible] def oplax : (act P V).OplaxLeftLinear C where
  δₗ := slide P V
  δₗ_naturality_left {X Y} f m := by
    apply slide_ext P V
    intro v x z
    exact move_natural (U) V X (raw P m) f v x z
  δₗ_naturality_right X {m n} f := by
    apply slide_ext P V
    intro v x z
    let a := (show raw P m ⟶ raw P n from f).hom.hom
    change move (U) V X (raw P n) (v ⊗ₜ[k] (x ⊗ₜ[k] a z)) =
      (a.lTensor V.V).lTensor _ (move (U) V X (raw P m) (v ⊗ₜ[k] (x ⊗ₜ[k] z)))
    simp only [move_basis (U) V X _ (Module.finBasis k ((U).obj X)),map_sum,LinearMap.lTensor_tmul]
  δₗ_associativity X Y m := by
    apply (cancel_epi ((act P V).map (αₗ X Y m).inv)).mp
    rw [← Category.assoc _ ((act P V).map (αₗ X Y m).hom),← (act P V).map_comp,Iso.inv_hom_id,(act P V).map_id,Category.id_comp]
    apply (cancel_mono (αₗ X Y ((act P V).obj m)).inv).mp
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    apply slide_ext P V
    intro v x t
    induction t using TensorProduct.inductionOn with
    | tmul y z => exact move_tensor (U) V X (raw P m) Y v x y z
    | add _ _ a b => simp only [TensorProduct.tmul_add,map_add,a,b]
  δₗ_unitality_inv m := by
    apply (ModuleCat.isFG k).ι.map_injective (X := raw P ((act P V).obj m))
      (Y := raw P ((𝟙_ C) ⊙ₗ (act P V).obj m))
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v z
    exact (move_unit (U) V (raw P m) v z).symm

@[instance_reducible] def linear : (act P V).LeftLinear C := by
  let := oplax P V
  exact ModuleColineator.strong _

end Dual
end CatLib.FiniteFiberFunctor
