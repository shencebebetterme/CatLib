/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:57:56 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Coinduction

/-! # The coinduction endofunctor and its coefficient at the regular module -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

open Limits
namespace Inclusion

def coefficient : P.base ⟶ P.action.obj (regular N) :=
  ModuleCat.ofHom (X:=P.base) (Y:=P.action.obj (regular N)) {
    toFun := fun x : M => (P.pair x).hom
    map_add' := fun x y : M => by
      apply P.coind_ext
      intro z
      change P.E (z * (x+y)) = P.E (z*x) + P.E (z*y)
      rw [mul_add,map_add]
    map_smul' := fun a (x : M) => by
      apply P.coind_ext
      intro z
      exact congrArg P.E (mul_assoc z (P.ι a) x).symm }

theorem coefficient_comm (a : N) :
    P.rightMul a ≫ P.coefficient = P.coefficient ≫ P.action.map (regularEnd N (.op a)).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : M)
  apply P.coind_ext
  intro y
  change P.E (y * ((x : M) * P.ι a)) = P.E (y * (x : M)) * a
  rw [← mul_assoc,P.right]

theorem action_linear : P.action.Linear ℂ where
  map_smul {X Y} f c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply P.coind_ext
    intro y
    let g : P.coind.obj Y := (P.coind.map f).hom v
    change algebraMap ℂ N c • P.entries g y = P.entries g (y * P.ι (algebraMap ℂ N c))
    have h : P.ι (algebraMap ℂ N c) = algebraMap ℂ M c := P.ι.commutes c
    rw [h,← Algebra.commutes,← h,P.entries_left]

end Inclusion

namespace Basis
variable {P} (B : Basis P)

def recover (f : P.coind.obj (regular N)) : M := ∑ i, star (B.b i) * P.ι (P.entries f (B.b i))

theorem recover_left (x : M) : B.recover (P.coefficient.hom x) = x := B.expand_star x

theorem recover_right (f : P.coind.obj (regular N)) :
    P.coefficient.hom (B.recover f) = f := by
  apply P.coind_ext
  intro x
  change P.E (x * B.recover f) = _
  simp only [recover,Finset.mul_sum,map_sum,← mul_assoc,P.right]
  have h := congrArg (fun z : M => P.entries f z) (B.expand x)
  rw [map_sum] at h
  exact (Finset.sum_congr rfl fun _ _ => (P.entries_left f _ _).symm).trans h

def coefficientIso : P.base ≅ P.action.obj (regular N) :=
  LinearEquiv.toModuleIso (LinearEquiv.ofBijective P.coefficient.hom
    ⟨Function.LeftInverse.injective B.recover_left,Function.RightInverse.surjective B.recover_right⟩)

def selfAdjunction : P.action ⊣ P.action :=
  B.adjunction.comp (ModuleCat.restrictCoextendScalarsAdj P.ι.toRingHom)

def functor : RightExactEnd ℂ N := by
  have := B.selfAdjunction.isLeftAdjoint
  exact ⟨P.action,⟨inferInstanceAs (PreservesFiniteColimits P.action),P.action_linear⟩,
    inferInstanceAs (PreservesFilteredColimits P.action)⟩

end Basis

end CatLib.Subfactor
