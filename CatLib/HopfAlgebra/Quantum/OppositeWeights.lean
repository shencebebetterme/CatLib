/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:26:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestCoefficient
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Invariant forms from opposite extremal weights -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Module HopfAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι V : Type*} [Field k] {D : Datum k ι} [AddCommGroup V] [Module k V]
    (ρ : U D →ₐ[k] End k V) (v u : V) (f g : V →ₗ[k] k)

theorem invariant_of_coefficients
    (cyc : ∀ y, ∃ r, ρ r v = y) (top : ∀ y, ∃ r, ρ r u = y)
    (sep : ∀ y, (∀ r, f (ρ r y) = 0) → y = 0)
    (eq : ∀ r, f (ρ r v) = g (ρ (antipode k r) u)) :
    ∃ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ r x y, b (ρ r x) y = b x (ρ (antipode k r) y) := by
  let h : U D →ₗ[k] V := (LinearMap.applyₗ v).comp ρ.toLinearMap
  let t : U D →ₗ[k] V →ₗ[k] k :=
    (LinearMap.llcomp k V V k g).comp (ρ.toLinearMap.comp (antipode k))
  have ker : LinearMap.ker h ≤ LinearMap.ker t := by
    intro r hr
    change ρ r v = 0 at hr
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := top y
    obtain ⟨c,rfl⟩ := (hasBijectiveAntipode D).2 a
    change g (ρ (antipode k r) (ρ (antipode k c) u)) = 0
    rw [← End.mul_apply,← map_mul,← antipode_mul_antidistrib,← eq,
      map_mul,End.mul_apply,hr,map_zero,map_zero]
  let b := h.liftOfSurjective cyc ⟨t,ker⟩
  have app (r : U D) (y : V) : b (ρ r v) y = g (ρ (antipode k r) y) := by
    change b (h r) y = t r y
    have e : b (h r) = t r := LinearMap.equivOfSurjective_apply (show Function.Surjective h from cyc) ker
    rw [e]
  refine ⟨b,?_,?_⟩
  · intro x hx
    by_contra! e
    apply hx
    obtain ⟨a,rfl⟩ := cyc x
    apply sep
    intro r
    rw [← End.mul_apply,← map_mul,eq,antipode_mul_antidistrib,map_mul,End.mul_apply,← app,e]
  intro r x y
  obtain ⟨a,rfl⟩ := cyc x
  rw [← End.mul_apply,← map_mul,app,app,antipode_mul_antidistrib,map_mul,End.mul_apply]

/-- Opposite extremal characters force a nondegenerate invariant form. -/
theorem invariant_of_extremal (χ : ι → kˣ) (norm : f v = g u)
    (raise : ∀ i y, f (ρ (E D i) y) = 0) (lower : ∀ i, ρ (F D i) v = 0)
    (wt : ∀ i, ρ (K D i) v = (χ i : k) • v)
    (upper : ∀ i, ρ (E D i) u = 0) (down : ∀ i y, g (ρ (F D i) y) = 0)
    (inv : ∀ i, ρ (Kinv D i) u = (χ i : k) • u)
    (dual : ∀ i y, g (ρ (Kinv D i) y) = g y * χ i)
    (cyc : ∀ y, ∃ r, ρ r v = y) (top : ∀ y, ∃ r, ρ r u = y)
    (sep : ∀ y, (∀ r, f (ρ r y) = 0) → y = 0) :
    ∃ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ r x y, b (ρ r x) y = b x (ρ (antipode k r) y) := by
  apply invariant_of_coefficients ρ v u f g cyc top sep
  let a : U D →ₗ[k] k := f.comp ((LinearMap.applyₗ v).comp ρ.toLinearMap)
  let c : U D →ₗ[k] k := g.comp ((LinearMap.applyₗ u).comp (ρ.toLinearMap.comp (antipode k)))
  suffices a = c from fun r => LinearMap.congr_fun this r
  apply lowest_coefficient_ext χ
  · change f (ρ 1 v) = g (ρ (antipode k 1) u)
    simp [antipode_one,norm]
  · intro i r
    change f (ρ _ v) = 0
    rw [map_mul,End.mul_apply,raise]
  · intro i r
    change g (ρ (antipode k (gen D (.E i) * r)) u) = 0
    rw [antipode_mul_antidistrib,antipode_gen,antipodeValue,map_mul,map_neg,map_mul,
      End.mul_apply,LinearMap.neg_apply,End.mul_apply,inv,map_smul,upper]
    simp
  · intro i r
    change f (ρ _ v) = 0
    rw [map_mul,End.mul_apply,lower,map_zero,map_zero]
  · intro i r
    change g (ρ (antipode k (r * gen D (.F i))) u) = 0
    rw [antipode_mul_antidistrib,antipode_gen,antipodeValue,map_mul,map_neg,map_mul,
      End.mul_apply,LinearMap.neg_apply,End.mul_apply,map_neg,neg_eq_zero]
    apply (mul_eq_zero.mp _).resolve_right (χ i).ne_zero
    rw [← dual i,← End.mul_apply,← map_mul,Kinv_mul_K,map_one,End.one_apply,down]
  · intro i r
    change f (ρ _ v) = f (ρ r v) * _
    rw [map_mul,End.mul_apply,wt,map_smul,map_smul,smul_eq_mul,mul_comm]
  intro i r
  change g (ρ (antipode k (r * gen D (.K i))) u) = g (ρ (antipode k r) u) * _
  rw [antipode_mul_antidistrib,antipode_gen,antipodeValue,map_mul,End.mul_apply,dual]

end CatLib.QuantumGroup
