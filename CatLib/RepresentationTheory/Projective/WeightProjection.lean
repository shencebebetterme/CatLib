/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:24:15 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightInertia

/-! # Projection of a class function to an extension of its weight

Projecting to a character of the larger normal subgroup B forces the
support into the inertia subgroup J. The proof uses translation and
conjugation identities, so only B needs to be finite.
-/

public section
namespace CatLib.ProjectiveRep.WeightInertia

open Subgroup MulAut

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable (i : WeightInertia G A χ J B φ) {f : E → k} (hf : WeightFunction G A χ f)
include i hf

/-- The unnormalized projection is a class function on J of weight φ. -/
theorem weightProjection [Fintype B] :
    WeightFunction J B φ (fun x => ∑ b : B, (φ b : k)⁻¹ * f (b.val * x)) := by
  let P (x : E) := ∑ b : B, (φ b : k)⁻¹ * f (b.val * x)
  have left {a : E} (ha : a ∈ B) (x : E) : P (a*x) = (φ a : k) * P x := by
    let c : B := ⟨a,ha⟩
    dsimp only [P]
    conv_rhs =>
      rw [← Equiv.sum_comp (Equiv.mulRight c), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change _ = (φ a : k) * ((φ (b.val * a) : k)⁻¹ * f (b.val * a * x))
    rw [i.upper.mul b.property ha, Units.val_mul, mul_inv, mul_assoc]
    rw [mul_left_comm (φ a : k), mul_inv_cancel_left₀ (φ a).ne_zero, mul_assoc b.val]
  have invariant {g : E} (hg : g ∈ J) (x : E) : P (conj g x) = P x := by
    let e : B ≃ B := Equiv.subtypeEquiv (conj g).toEquiv
      (mem_normalizer_iff.mp (i.upper.normal hg))
    dsimp only [P]
    conv_lhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro b _
    change (φ (conj g b) : k)⁻¹ * f (conj g b * conj g x) = _
    rw [i.upper.invariant hg b.property, ← map_mul, hf.invariant (i.le hg)]
  refine ⟨?_, fun ha => left ha, fun hg => invariant hg⟩
  intro x ne
  obtain ⟨b, _, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have hx : x ∈ G := (G.mul_mem_cancel_left (i.le (i.upper.le b.property))).mp
    (hf.support (right_ne_zero_of_mul nz))
  apply i.stab x hx
  intro c hc
  have hxc : conj x c ∈ B := (mem_normalizer_iff.mp (i.normal hx) c).mp hc
  apply Units.ext
  apply mul_right_cancel₀ ne
  change (φ (conj x c) : k) * P x = (φ c : k) * P x
  rw [← left hxc, ← left hc, ← invariant (i.upper.le hc) (conj x c * x)]
  simp [conj_apply, mul_assoc]

end CatLib.ProjectiveRep.WeightInertia
