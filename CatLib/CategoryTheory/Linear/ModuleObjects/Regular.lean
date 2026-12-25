/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:27:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Families

/-! # Evaluating a transformation on the regular family
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

namespace Families
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable (k : Type u) [CommRing k] (I : Type u)

variable (K : Type u) [CommRing K] [Algebra k K]

/-- The constant family of regular modules. -/
def regular : ModuleObjects k K (Objects k I) where
  obj := (CategoryTheory.Functor.const _).obj (ModuleCat.of k K)
  ρ := {
    toFun a := .of (Discrete.natTrans fun _ => ModuleCat.ofHom (Algebra.lmul k K a))
    map_zero' := End.ext (NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x : K => zero_mul x)))
    map_one' := End.ext (NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x : K => one_mul x)))
    map_add' a b := End.ext (NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x : K => add_mul a b x)))
    map_mul' a b := End.ext (NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun x : K => mul_assoc a b x)))
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact End.ext (NatTrans.ext (funext fun i =>
        ModuleCat.hom_ext (LinearMap.ext fun x : K => by change (r • (1 : K)) * x = r • x; rw [smul_mul_assoc, one_mul]))) }

/-- The induced functor on families with a K-action. -/
abbrev induced := lift k K (𝟭 (Objects k I))

variable {k I K}

/-- A separate central coefficient in each component. -/
def diagonal (a : I → K) : End (induced k I K) := .of {
  app X := ⟨Discrete.natTrans fun i => (X.ρ (a i.as)).asHom.app i, fun b => by
    apply NatTrans.ext
    funext i
    have e : X.ρ (a i.as) * X.ρ b = X.ρ b * X.ρ (a i.as) := by
      rw [← map_mul, ← map_mul, mul_comm]
    exact NatTrans.congr_app (congrArg End.asHom e) i⟩
  naturality X Y f := ext (NatTrans.ext (funext fun i =>
    (NatTrans.congr_app (comm f (a i.as)) i).symm)) }

/-- The coefficient of a natural transformation at one index. -/
def value (s : End (induced k I K)) (i : I) : K :=
  ((hom (s.asHom.app (regular k I K))).app ⟨i⟩).hom (1 : K)

theorem diagonal_value (a : I → K) (i : I) :
    value (diagonal (k := k) a) i = a i := mul_one (a i)

theorem value_add (s t : End (induced k I K)) (i : I) :
    value (s+t) i = value s i + value t i := rfl

end Families

end CatLib.ModuleObjects
