/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:35:56 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Adapting a cocycle to a subgroup algebra

Schauenburg, *A Higher Frobenius-Schur Indicator Formula for Group-Theoretical
Fusion Categories*, Proposition 2.5. The restriction of the gauge trivializes
the given subgroup multiplication at the same time.
-/

public section
namespace CatLib.IsSubgroupAlgebraCochain

variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  {H : Subgroup G} {ψ : H → H → A}

private theorem section_exists (H : Subgroup G) :
    ∃ (q : G → G) (u : G → H), (∀ a, q a * u a = a) ∧ (∀ t : H, q t = 1) ∧
      (∀ (a : G) (t : H), q (a*t) = q a) := by
  obtain ⟨S, hS, h1⟩ := H.exists_isComplement_left 1
  refine ⟨fun a => hS.toLeftFun a, fun a => ⟨_, hS.inv_toLeftFun_mul_mem a⟩,
    fun a => mul_inv_cancel_left _ _, ?_, ?_⟩
  · intro t
    change (hS.leftQuotientEquiv _ : G) = ((⟨1,h1⟩ : S) : G)
    apply congrArg Subtype.val
    apply hS.leftQuotientEquiv.eq_symm_apply.mp
    change (t.val : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simp)
  · intro a t
    apply congrArg (fun x => (hS.leftQuotientEquiv x : G))
    change ((a * t.val : G) : G ⧸ H) = (a : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simp [mul_assoc])

/-- Adapt a normalized associator and remove the subgroup cochain in one gauge.
The cochain itself need not be normalized. -/
theorem adaptation (law : IsSubgroupAlgebraCochain ω H ψ)
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) :
    ∃ η : G → G → A, (∀ (a b : G) (t : H), ω a b t = associatorCoboundary η a b t) ∧
      (∀ s t : H, ψ s t * η s t = 1) ∧
      (∀ a, η 1 a = (ψ 1 1)⁻¹) ∧ (∀ a, η a 1 = (ψ 1 1)⁻¹) := by
  obtain ⟨q, u, dec, unit, coset⟩ := section_exists H
  have hu (s : H) : u s = s := Subtype.ext (by simpa [unit] using dec s)
  have um (a : G) (s : H) : u (a*s) = u a * s := by
    apply Subtype.ext
    apply mul_left_cancel (a := q a)
    rw [Subgroup.coe_mul, ← mul_assoc, dec]
    simpa only [coset] using dec (a*s)
  let F (a : G) (s : H) := (ψ (u a) s * ω (q a) (u a) s)⁻¹
  have res (s t : H) : F s t = (ψ s t)⁻¹ := by simp [F, unit, hu, n.left]
  have pair (a : G) (s t : H) :
      ω a s t = F s t * F a (s*t) / (F (a*s) t * F a s) := by
    have p := congrArg Additive.ofMul (h (q a) (u a) s t)
    have l := congrArg Additive.ofMul (law (u a) s t)
    rw [dec] at p
    rw [res]
    apply Additive.ofMul.injective
    simp only [F, um, coset, Subgroup.coe_mul, ofMul_mul, ofMul_inv, ofMul_div] at p l ⊢
    linear_combination (norm := abel) p - l
  let η (a b : G) := ω a (q b) (u b) * F (a*q b) (u b)
  have r (a : G) (t : H) : η a t = F a t := by simp [η, unit, hu, n.middle]
  have uq (a : G) : u (q a) = 1 := by
    have eq := coset (q a) (u a)
    rw [dec] at eq
    apply Subtype.ext
    apply mul_left_cancel (a := q a)
    simpa only [← eq, Subgroup.coe_one, mul_one] using dec (q a)
  have le (s : H) : ψ 1 s = ψ 1 1 := by
    symm
    simpa [n.left, inv_mul_eq_one] using law.left_unit s
  have ri (s : H) : ψ s 1 = ψ 1 1 := by
    symm
    simpa [n.middle, inv_mul_eq_one] using law.right_unit s
  refine ⟨η, ?_, fun s t => by rw [r, res, mul_inv_cancel], ?_, ?_⟩
  case refine_2 => intro a; simp [η, F, n.left, uq, le, n.middle]
  case refine_3 =>
    intro a
    change η a (1 : H) = _
    rw [r]
    simp [F, ri, n.right]
  intro a b t
  rw [associatorCoboundary, r, r]
  have p := congrArg Additive.ofMul (h a (q b) (u b) t)
  have d := congrArg Additive.ofMul (pair (a*q b) (u b) t)
  rw [dec] at p
  rw [res, mul_assoc a, dec] at d
  have fb : F b t = (ψ (u b) t * ω (q b) (u b) t)⁻¹ := rfl
  rw [fb]
  apply Additive.ofMul.injective
  simp only [η, um, coset, Subgroup.coe_mul, ofMul_mul, ofMul_inv, ofMul_div] at p d ⊢
  linear_combination (norm := abel) d - p

/-- The new associator is normalized, cohomologous to the old one,
and identically one on G × G × H. -/
theorem adapted_gauge (law : IsSubgroupAlgebraCochain ω H ψ)
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) :
    ∃ (v : G → G → G → A) (η : G → G → A), IsAssociatorCocycle v ∧
      IsNormalizedAssociator v ∧ IsAssociatorGauge ω v η ∧
      (∀ (a b : G) (t : H), v a b t = 1) ∧ (∀ s t : H, ψ s t * η s t = 1) := by
  obtain ⟨η, e, r, l, u⟩ := law.adaptation h n
  let v (a b c : G) := ω a b c / associatorCoboundary η a b c
  refine ⟨v, η, ?_, ⟨?_, ?_, ?_⟩, fun a b c => (div_mul_cancel _ _).symm,
    fun a b t => div_eq_one.mpr (e a b t), r⟩
  · intro a b c d
    simp only [v, div_mul_div_comm, h a b c d, associatorCoboundary_isCocycle η a b c d]
  · intro a b
    simp [v, associatorCoboundary, n.left, l]
  · intro a b
    simp [v, associatorCoboundary, n.middle, l, u, mul_comm]
  · intro a b
    simp [v, associatorCoboundary, n.right, u]

end CatLib.IsSubgroupAlgebraCochain
