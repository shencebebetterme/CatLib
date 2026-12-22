/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:45:11 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Algebra

/-! # Action of the cofree module represents natural families -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {D : Type*} [Category* D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {X Y : D}
local notation "M" => leftActionMonad D (cofree k H)

theorem product_eval (p : Module.Dual k V.V) (q : Module.Dual k W.V) (X : D) :
    (αₗ V W X).inv ≫ bind (tensorFunctional p q) ⊵ₗ X =
    V ⊴ₗ (bind q ⊵ₗ X) ≫ bind p ⊵ₗ ((A) ⊙ₗ X) ≫ (M).μ.app X := by
  have h := actionAssocIso_inv_naturality (bind p) (bind q) (𝟙 X)
  rw [actionHom_id,actionHom_id,actionHom_def'] at h
  change _ = _ ≫ _ ≫ (αₗ (A) (A) X).inv ≫ mult k H ⊵ₗ X
  rw [← bind_tensor,comp_actionHomLeft,← assoc,← h,assoc,assoc]

variable [Abelian D] [Linear k D]

def bindLinear (V : FiniteModuleRep k H) :
    Module.Dual k V.V →ₗ[k] (V ⟶ cofree k H) where
  toFun := bind
  map_add' p q := criterion fun x => by
    change (c) ((bind (p + q)).hom.hom x) = (c) ((bind p).hom.hom x + (bind q).hom.hom x)
    rw [value,map_add,value,value,LinearMap.add_apply]
  map_smul' r p := criterion fun x => by
    change (c) ((bind (r • p)).hom.hom x) = (c) (r • (bind p).hom.hom x)
    rw [value,map_smul,value,LinearMap.smul_apply]

@[ext] structure Datum (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    {D : Type*} [Category* D] [Abelian D] [Linear k D]
    [MonoidalLeftAction (FiniteModuleRep k H) D] (X : D) where
  α (V : FiniteModuleRep k H) : Module.Dual k V.V →ₗ[k] (V ⊙ₗ X ⟶ X)
  natural {V W : FiniteModuleRep k H} (f : V ⟶ W) (q : Module.Dual k W.V) :
    f ⊵ₗ X ≫ α W q = α V (q.comp f.hom.hom)
  unit : α (𝟙_ _) (unitFunctional k H) = (λₗ[FiniteModuleRep k H] X).hom
  mul (V W : FiniteModuleRep k H) (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (αₗ V W X).inv ≫ α (V ⊗ W) (tensorFunctional p q) =
      V ⊴ₗ α W q ≫ α V p

namespace Datum
variable (e : Datum k H X)

theorem formula (p : Module.Dual k V.V) :
    bind p ⊵ₗ X ≫ e.α (A) (c) = e.α V p := by
  rw [e.natural,show (c).comp (bind p).hom.hom = p from LinearMap.ext (value p)]

def model : (M).Algebra where
  «A» := X
  a := e.α (A) (c)
  unit := by
    change ((λₗ[FiniteModuleRep k H] X).inv ≫ bind (unitFunctional k H) ⊵ₗ X) ≫ _ = _
    rw [assoc,e.formula,e.unit,Iso.inv_hom_id]
  assoc := by
    change ((αₗ (A) (A) X).inv ≫ bind (tensorFunctional (c) (c)) ⊵ₗ X) ≫ _ = _
    rw [assoc,e.formula,e.mul]
    rfl

end Datum

end Recognition
end CatLib.SchemeAction