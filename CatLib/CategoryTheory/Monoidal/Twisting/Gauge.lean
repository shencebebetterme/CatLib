/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:36:13 +08:00
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Gauge equivalence from a pair of homomorphisms

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
The two homomorphisms to a common group need not have commuting images.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting

variable {G H : Type*} [Group G] [Group H] (l r : G →* H)

/-- Left multiplication through one map and inverse right multiplication through the other. -/
@[instance_reducible] def gaugeAction : MulAction G H where
  smul c a := l c * a * (r c)⁻¹
  one_smul a := by change l 1 * a * (r 1)⁻¹ = a; simp
  mul_smul c d a := by
    change l (c * d) * a * (r (c * d))⁻¹ = l c * (l d * a * (r d)⁻¹) * (r c)⁻¹
    simp only [map_mul, mul_inv_rev, mul_assoc]

/-- An arrow from `a` to `b` in the action groupoid. -/
def Gauge (a b : H) : Prop := ∃ c, l c * a = b * r c

theorem gauge_iff (a b : H) :
    Gauge l r a b ↔ ∃ c, (gaugeAction l r).smul c a = b :=
  exists_congr fun _ => mul_inv_eq_iff_eq_mul.symm

theorem gauge_equivalence : Equivalence (Gauge l r) where
  refl a := ⟨1, by simp⟩
  symm := by
    rintro a b ⟨c, h⟩
    exact ⟨c⁻¹, by rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]⟩
  trans := by
    rintro a b d ⟨c, h⟩ ⟨e, k⟩
    exact ⟨e * c, by rw [map_mul, map_mul, mul_assoc, h, ← mul_assoc, k, mul_assoc]⟩

/-- Restrict the orbit relation to a family of cochains. -/
def gaugeSetoid {S : Type*} (v : S → H) : Setoid S :=
  Setoid.comap v ⟨Gauge l r, gauge_equivalence l r⟩

/-- Multiplication of cochains respects gauge when both homomorphisms land in the center. -/
theorem gauge_mul (hl : ∀ c x, Commute (l c) x) (hr : ∀ c x, Commute (r c) x)
    {a b d e : H} (h : Gauge l r a b) (k : Gauge l r d e) :
    Gauge l r (a * d) (b * e) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨c * t, ?_⟩
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (l t), (hl t a).eq, mul_assoc a, ← mul_assoc (l c),
    hc, mul_assoc, ht, ← mul_assoc (r c), (hr c e).eq, mul_assoc, mul_assoc]

end CatLib.Twisting
