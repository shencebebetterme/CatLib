/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:58:36 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantWeight
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A matrix model for an invariant weight

Realize the weight on all functions f : G → k satisfying f(ag) = χ(a) f(g).
Right translation represents G and the delta function of A detects
the identity coset. This avoids choices of representatives for G/A.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

universe u v

variable {E : Type v} [Group E] {k : Type u} [Field k] {G A : Subgroup E} {χ : E → kˣ}

/-- Matrices of group elements, with a linear functional detecting A.
Only values on G are used. -/
structure WeightModel (G A : Subgroup E) (χ : E → kˣ) (D : Type*) [Ring D] [Algebra k D] where
  ρ : E → D
  mul : ∀ {g h}, g ∈ G → h ∈ G → ρ (g*h) = ρ g * ρ h
  one : ρ 1 = 1
  scalar : ∀ {a}, a ∈ A → ρ a = (χ a : k) • (1 : D)
  τ : D →ₗ[k] k
  unit : τ 1 = 1
  vanish : ∀ {g}, g ∈ G → g ∉ A → τ (ρ g) = 0

namespace InvariantWeight

/-- The induced space for the one-dimensional representation χ. -/
def inducedSpace (G A : Subgroup E) (χ : E → kˣ) : Submodule k (G → k) where
  carrier := {f | ∀ a : G, a.val ∈ A → ∀ t : G, f (a*t) = (χ a.val : k) * f t}
  zero_mem' := by intro a _ t; simp
  add_mem' := by
    intro f g hf hg a ha t
    simp only [Pi.add_apply, hf a ha, hg a ha, mul_add]
  smul_mem' := by
    intro c f hf a ha t
    simp only [Pi.smul_apply, smul_eq_mul, hf a ha, mul_left_comm c]

/-- Right translation on the induced space. -/
def rightShift (A : Subgroup E) (χ : E → kˣ) (g : G) :
    Module.End k (inducedSpace G A χ) where
  toFun f := ⟨fun t => f.val (t*g), fun a ha t => by dsimp; rw [mul_assoc, f.property a ha]⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Every invariant weight has a matrix model over the original field. -/
theorem exists_model [Finite E] (w : InvariantWeight G A χ) :
    ∃ (D : Type (max u v)) (_ : Ring D) (_ : Algebra k D),
      Nontrivial D ∧ FiniteDimensional k D ∧ Nonempty (WeightModel G A χ D) := by
  classical
  let V := inducedSpace G A χ
  let δ : V := ⟨fun g => if g.val ∈ A then (χ g.val : k) else 0, by
    intro a ha t
    dsimp only
    simp only [Subgroup.coe_mul, A.mul_mem_cancel_left ha]
    split
    · next ht => rw [w.mul ha ht, Units.val_mul]
    · rw [mul_zero]⟩
  have value : δ.val 1 = 1 := by simp [δ, w.one]
  have : Nontrivial V := ⟨δ, 0, fun h => by rw [h] at value; exact zero_ne_one value⟩
  let R (g : E) : Module.End k V := if h : g ∈ G then rightShift A χ (G := G) ⟨g,h⟩ else 0
  let τ : Module.End k V →ₗ[k] k :=
    { toFun F := (F δ).val 1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨Module.End k V, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨R, ?_, ?_, ?_, τ, value, ?_⟩⟩
  · intro g h hg hh
    simp only [R, dite_eq_left (G.mul_mem hg hh), dite_eq_left hg, dite_eq_left hh]
    refine LinearMap.ext fun f => Subtype.ext (funext fun t => ?_)
    change f.val (t * (⟨g,hg⟩ * ⟨h,hh⟩ : G)) = f.val (t * ⟨g,hg⟩ * ⟨h,hh⟩)
    rw [mul_assoc]
  · rw [show R 1 = rightShift A χ (1 : G) from dite_eq_left G.one_mem]
    exact LinearMap.ext fun f => Subtype.ext (funext fun t => congrArg f.val (mul_one t))
  · intro a ha
    let b : G := ⟨a, w.le ha⟩
    rw [show R a = rightShift A χ b from dite_eq_left (w.le ha)]
    refine LinearMap.ext fun f => Subtype.ext (funext fun t => ?_)
    change f.val (t*b) = (χ a : k) * f.val t
    have e := f.property (conj t b) (w.conj_mem t.property ha) t
    rw [conj_apply, inv_mul_cancel_right] at e
    exact e.trans (congrArg (fun c : kˣ => (c : k) * f.val t) (w.invariant t.property ha))
  · intro g hg no
    rw [show R g = rightShift A χ (G := G) ⟨g,hg⟩ from dite_eq_left hg]
    change δ.val (1 * (⟨g,hg⟩ : G)) = 0
    rw [one_mul]
    exact ite_eq_right no

end InvariantWeight
end CatLib.ProjectiveRep
