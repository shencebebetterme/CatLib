/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:01:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TestingTower
public import CatLib.FusionCategory.Frobenius.Deformation.TracePowers

/-! # Two sufficient arithmetic assertions for the unrestricted cohomology tests

The simple trace formulation needs no statement in rank one or two.
In either case the residue characteristics may run over any unbounded set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Growth Sphere Hodge
variable {r : ℕ}

theorem TowerFor.mono {T U : ArithmeticInput} (t : TowerFor r T)
    (a : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ∀ p : ℕ, U ℓ p → T ℓ p) : TowerFor r U := by
  obtain ⟨D,e⟩ := t
  refine ⟨D,?_⟩
  intro ℓ _ κ p hp ne V o v
  obtain ⟨f,w,α,s,h,m⟩ := e ℓ κ p hp ne V o v
  exact ⟨f,w,α,s,fun u => h (a ℓ p u),m⟩

def EitherInput : ArithmeticInput := fun ℓ _ p => LineFiniteness ℓ p ∨ SimpleTrace ℓ p

theorem TowerFor.three_point (t : TowerFor r EitherInput) : TestTower r :=
  t.mono (fun _ _ _ => Or.inl)

def SimpleTraces : Prop := Unbounded (fun ℓ _ p => SimpleTrace ℓ p)

theorem TowerFor.traces (t : TowerFor r EitherInput) (h : SimpleTraces) : AllLengths r := by
  refine fun n hn => t.ordered ?_ (by omega)
  intro ℓ _ a N
  obtain ⟨p,hp,b,u⟩ := h ℓ a N
  exact ⟨p,hp,b,Or.inr u⟩

end CatLib.Frobenius.Deformation
