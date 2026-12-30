/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:20:56 +08:00
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-! # A residue field for bounded sequences

Killing all null sequences in a maximal quotient of the algebra of
bounded sequences preserves characteristic zero. A sequence separated
from zero is a unit, hence survives in every such quotient. There is
no completeness assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Filter Topology

variable (K : Type) [NormedField K]

def boundedSequences : Subring (ℕ → K) where
  carrier := {u | ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C}
  zero_mem' := ⟨0,fun _ => (norm_zero : ‖(0 : K)‖ = 0).le⟩
  one_mem' := ⟨1,fun _ => (norm_one : ‖(1 : K)‖ = 1).le⟩
  add_mem' := by
    rintro x y ⟨C,h⟩ ⟨D,k⟩
    exact ⟨C+D,fun i => (norm_add_le _ _).trans (add_le_add (h i) (k i))⟩
  neg_mem' := by
    rintro x ⟨C,h⟩
    exact ⟨C,fun i => (norm_neg _).le.trans (h i)⟩
  mul_mem' := by
    rintro x y ⟨C,h⟩ ⟨D,k⟩
    exact ⟨C*D,fun i => (norm_mul _ _).le.trans
      (mul_le_mul (h i) (k i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩

namespace boundedSequences

abbrev R := ↥(boundedSequences K)

def nullIdeal : Ideal (R K) where
  carrier := {u | Tendsto u.val atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := by
    change Tendsto x.val atTop (𝓝 0) at hx
    change Tendsto y.val atTop (𝓝 0) at hy
    simpa only [zero_add] using! hx.add hy
  smul_mem' u x hx := by
    obtain ⟨C,h⟩ := u.property
    change Tendsto x.val atTop (𝓝 0) at hx
    change Tendsto (fun i => u.val i * x.val i) atTop (𝓝 0)
    simp_rw [mul_comm (u.val _)]
    exact hx.zero_mul_isBoundedUnder_le ⟨C,eventually_map.mpr (Eventually.of_forall h)⟩

def eval (n : ℕ) : R K →+* K :=
  (Pi.evalRingHom (fun _ : ℕ => K) n).comp (boundedSequences K).subtype

def constant : K →+* R K :=
  (Pi.constRingHom ℕ K).codRestrict _ (fun x => ⟨‖x‖,fun _ => le_rfl⟩)

theorem residue [CharZero K] :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (π : R K →+* F),
      ∀ x : R K, Tendsto x.val atTop (𝓝 0) → π x = 0 := by
  have proper : nullIdeal K ≠ ⊤ := by
    intro h
    have z : Tendsto (fun _ : ℕ => (1 : K)) atTop (𝓝 0) :=
      show (1 : R K) ∈ nullIdeal K by rw [h]; trivial
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds z)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ proper
  let F := R K ⧸ m
  let : Field F := Ideal.Quotient.field m
  let π := Ideal.Quotient.mk m
  let e : K →+* F := π.comp (constant K)
  have hc : CharZero F := ⟨fun a b h => Nat.cast_injective (R := K)
    (e.injective (by rw [map_natCast,map_natCast,h]))⟩
  exact ⟨F,inferInstance,hc,π,fun _ h => (Ideal.Quotient.eq_zero_iff_mem).mpr (le h)⟩

variable {K}

theorem survives {F : Type} [Field F] (π : R K →+* F)
    {x : R K} {ε : ℝ} (pos : 0 < ε) (h : ∀ i, ε ≤ ‖x.val i‖) : π x ≠ 0 := by
  let y : R K := ⟨fun i => (x.val i)⁻¹,ε⁻¹,fun i =>
    (norm_inv _).le.trans (inv_anti₀ pos (h i))⟩
  have mul : x * y = 1 := Subtype.ext (funext fun i =>
    mul_inv_cancel₀ (norm_pos_iff.mp (pos.trans_le (h i))))
  intro z
  have := congrArg π mul
  rw [map_mul,z,zero_mul,map_one] at this
  exact zero_ne_one this

end boundedSequences
end CatLib.Frobenius.External.Companion
