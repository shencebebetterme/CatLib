/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:39:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Skew.OrbitCoideal

/-! # A free orbit affords a simple representation -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf.Functions
open SkewMonoidAlgebra Coalgebra HopfAlgebra FiniteDual
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
open CategoryTheory FiniteModuleRep
variable (k : Type u) [Field k] {F G : Type u} [Group F] [Group G] [MulDistribMulAction F G]
variable [Finite F] [Finite G] (p : G)
local notation "H" => SkewMonoidAlgebra (G → k) F

local notation "X" => orbit k (F := F) p

theorem simple [CharZero k] (free : Function.Injective (fun f : F => f • p)) :
    Simple (X) := by
  let := semisimple k (F := F) (G := G)
  apply (semisimpleModules k (H) (X)).simple_of_scalar_end k
  let e (t s : F) : k := if s = t then 1 else 0
  constructor
  · intro a b eq
    have h := congrArg (fun u : End (X) => (u.asHom.hom.hom (e 1) : F → k) 1) eq
    change a * e 1 1 = b * e 1 1 at h
    simpa [e] using h
  intro u
  let T : Module.End k (F → k) := u.asHom.hom.hom
  refine ⟨T (e 1) 1,?_⟩
  apply End.ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (T (e 1) 1 • (v : F → k)) = T v
  funext t
  let a (g : G) : k := if g = t • p then 1 else 0
  have one : a (t • p) = 1 := by simp [a]
  have proj : (X).ρ (single 1 a) v = (v : F → k) t • e t := by
    funext s
    rw [orbit_single,inv_one,one_mul]
    have eq : s • p = t • p ↔ s = t := free.eq_iff
    simp [a,e,eq,mul_ite]
    split <;> simp [*]
  have perm : (X).ρ (single t 1) (e 1) = e t := by
    funext s
    rw [orbit_single]
    simp [e,inv_mul_eq_one,eq_comm]
  have h := congrArg (fun w : (X).V => (w : F → k) t) (u.asHom.comm (single 1 a) v)
  have j := congrArg (fun w : (X).V => (w : F → k) t) (u.asHom.comm (single t 1) (e 1))
  change T ((X).ρ (single 1 a) v) t = ((X).ρ (single 1 a) (T v) : F → k) t at h
  change T ((X).ρ (single t 1) (e 1)) t = ((X).ρ (single t 1) (T (e 1)) : F → k) t at j
  rw [perm,orbit_single,inv_mul_cancel,Pi.one_apply,one_mul] at j
  rw [proj,map_smul,Pi.smul_apply,orbit_single,one,inv_one,one_mul,one_mul,j] at h
  exact (mul_comm _ _).trans h

end CatLib.SkewHopf.Functions
