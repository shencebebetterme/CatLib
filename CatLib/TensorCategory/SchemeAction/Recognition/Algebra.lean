/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:38:17 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Trivializing
public import CatLib.TensorCategory.Module.LeftActionMonad

/-! # The trivializing algebra for a finite Hopf algebra -/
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

def bind (p : Module.Dual k V.V) : V ⟶ cofree k H := toCofree k H V p

theorem value (p : Module.Dual k V.V) (x : V.V) : (c) ((bind p).hom.hom x) = p x :=
  cofreeCounit_toCofree k H V p x

theorem criterion {f g : V ⟶ cofree k H}
    (e : ∀ x, (c) (f.hom.hom x) = (c) (g.hom.hom x)) : f = g :=
  (cofreeEquiv k H V).injective (LinearMap.ext e)

theorem bind_id : bind (c) = 𝟙 (A) :=
  criterion fun x => value (c) x

theorem bind_comp (f : V ⟶ W) (p : Module.Dual k W.V) :
    f ≫ bind p = bind (p.comp f.hom.hom) :=
  criterion fun x => (value p (f.hom.hom x)).trans (value (p.comp f.hom.hom) x).symm

def one (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] :
    𝟙_ _ ⟶ cofree k H := bind (unitFunctional k H)

def mult (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] :
    cofree k H ⊗ cofree k H ⟶ cofree k H := bind (tensorFunctional (cofreeCounit k H) (cofreeCounit k H))

theorem product (x y : (cofree k H).V) :
    (c) ((mult k H).hom.hom (x ⊗ₜ[k] y)) = (c) y * (c) x :=
  value (tensorFunctional (c) (c)) (x ⊗ₜ[k] y)

theorem bind_tensor (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (bind p ⊗ₘ bind q) ≫ mult k H = bind (tensorFunctional p q) := by
  apply (cofreeEquiv k H _).injective
  refine TensorProduct.ext' fun v w => ?_
  exact (product ((bind p).hom.hom v) ((bind q).hom.hom w)).trans
    ((congrArg₂ (· * ·) (value q w) (value p v)).trans
      (value (tensorFunctional p q) (v ⊗ₜ[k] w)).symm)

theorem unital (r : k) : (c) ((one k H).hom.hom r) = r :=
  value (unitFunctional k H) r

@[instance_reducible] def algebra (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : MonObj (cofree k H) where
  one := one k H
  mul := mult k H
  one_mul := by
    apply (cofreeEquiv k H _).injective
    refine TensorProduct.ext' fun (r : k) x => ?_
    exact (product ((one k H).hom.hom r) x).trans (by
      rw [unital,mul_comm]
      exact (map_smul (cofreeCounit k H) r x).symm)
  mul_one := by
    apply (cofreeEquiv k H _).injective
    refine TensorProduct.ext' fun x (r : k) => ?_
    exact (product x ((one k H).hom.hom r)).trans (by
      rw [unital]
      exact (map_smul (cofreeCounit k H) r x).symm)
  mul_assoc := by
    apply (cofreeEquiv k H _).injective
    refine TensorProduct.ext' fun a z => ?_
    change (cofree k H).V ⊗[k] (cofree k H).V at a
    induction a with
    | add a b h i => rw [TensorProduct.add_tmul,map_add,map_add,h,i]
    | tmul x y =>
      refine (product ((mult k H).hom.hom (x ⊗ₜ[k] y)) z).trans ?_
      refine Eq.trans ?_ (product x ((mult k H).hom.hom (y ⊗ₜ[k] z))).symm
      rw [product,product,mul_assoc]

end Recognition
end CatLib.SchemeAction