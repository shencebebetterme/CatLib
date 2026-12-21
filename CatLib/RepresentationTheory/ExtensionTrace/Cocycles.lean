/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:16:22 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Trace of a self-extension in derivation coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] End k V)

/-- Equation (6.18). The Leibniz identity implies the unit condition. -/
def space : Submodule k (A →ₗ[k] End k V) where
  carrier := {d | ∀ a b, d (a * b) = d a * ρ b + ρ a * d b}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he a b
    simp only [LinearMap.add_apply,hd a b,he a b,add_mul,mul_add]
    abel
  smul_mem' := by
    intro c d hd a b
    simp only [LinearMap.smul_apply,hd a b,smul_add,smul_mul_assoc,mul_smul_comm]

/-- Derivations with their additive and linear structures. -/
def cocycles := ↥(space ρ)

instance : AddCommGroup (cocycles ρ) := inferInstanceAs (AddCommGroup (space ρ))
instance : Module k (cocycles ρ) := inferInstanceAs (Module k (space ρ))

def cocycles.val {ρ : A →ₐ[k] End k V} : cocycles ρ →ₗ[k] (A →ₗ[k] End k V) :=
  (space ρ).subtype

theorem val_injective : Function.Injective (cocycles.val (ρ := ρ)) :=
  fun (_x _y : space ρ) e => Subtype.ext e

theorem leibniz (d : cocycles ρ) (a b : A) :
    d.val (a*b) = d.val a * ρ b + ρ a * d.val b := (show ↥(space ρ) from d).property a b

theorem unit (d : cocycles ρ) : d.val 1 = 0 := by
  have e := leibniz ρ d 1 1
  rw [one_mul,map_one ρ,one_mul,mul_one] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

def inner : End k V →ₗ[k] cocycles ρ where
  toFun t := show ↥(space ρ) from ⟨((LinearMap.mul k _ t) - (LinearMap.mul k _).flip t).comp ρ.toLinearMap,by
    intro a b
    change t * ρ (a*b) - ρ (a*b) * t = (t * ρ a - ρ a * t) * ρ b + ρ a * (t * ρ b - ρ b * t)
    rw [map_mul,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel⟩
  map_add' t u := by
    apply val_injective ρ
    apply LinearMap.ext
    intro a
    change (t+u)*ρ a - ρ a*(t+u) = (t*ρ a - ρ a*t) + (u*ρ a - ρ a*u)
    rw [add_mul,mul_add]
    abel
  map_smul' r t := by
    apply val_injective ρ
    apply LinearMap.ext
    intro a
    change (r • t)*ρ a - ρ a*(r • t) = r • (t*ρ a - ρ a*t)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

abbrev boundaries : Submodule k (cocycles ρ) := LinearMap.range (inner ρ)

/-- The quotient (6.19) by changes of linear splitting. -/
abbrev classes := (cocycles ρ) ⧸ boundaries ρ

def mk : cocycles ρ →ₗ[k] classes ρ := (boundaries ρ).mkQ

theorem onto : Function.Surjective (mk ρ) := Submodule.mkQ_surjective _

/-- The trace is independent of the chosen splitting. -/
def trace : classes ρ →ₗ[k] Dual k A :=
  (boundaries ρ).liftQ
    ((LinearMap.llcomp k A (End k V) k (LinearMap.trace k V)).comp (cocycles.val (ρ := ρ))) (by
      rintro _ ⟨t,rfl⟩
      apply LinearMap.ext
      intro a
      change LinearMap.trace k V (t * ρ a - ρ a * t) = 0
      rw [map_sub,LinearMap.trace_mul_comm,sub_self])

theorem trace_apply (d : cocycles ρ) (a : A) :
    trace ρ (mk ρ d) a = LinearMap.trace k V (d.val a) := rfl

theorem cyclic (x : classes ρ) (a b : A) :
    trace ρ x (a*b) = trace ρ x (b*a) := by
  obtain ⟨d,rfl⟩ := onto ρ x
  rw [trace_apply,trace_apply,leibniz,leibniz,map_add,map_add,
    LinearMap.trace_mul_comm _ (d.val a),LinearMap.trace_mul_comm _ (ρ a),add_comm]

theorem square_zero (x : classes ρ) {a b : A} (ha : ρ a = 0) (hb : ρ b = 0) :
    trace ρ x (a*b) = 0 := by
  obtain ⟨d,rfl⟩ := onto ρ x
  rw [trace_apply,leibniz,ha,hb,mul_zero,zero_mul,add_zero,map_zero]

end CatLib.ExtensionTrace
