/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# The group of quadratic forms on an abelian group

For abelian groups `A` and `M`, written multiplicatively, the quadratic forms on `A` with values
in `M` form a group under pointwise multiplication.

## Main definitions

* `mulQuadraticForms A M`: this group, a subgroup of the functions `A → M`.
-/

/-- The group `Quad(A)` of quadratic forms on an abelian group `A` with values in an abelian
group `M`, both written multiplicatively: the functions `q : A → M` with `q a⁻¹ = q a` for which
`b (a, d) = q (a * d) / (q a * q d)` is multiplicative in each variable, under pointwise
multiplication.  As `b` is symmetric, it is enough to ask this in the first variable.

Convention: any abelian group `A` and any abelian group of values; the source has `A` finite and the units of an algebraically closed field as values.

See more: egno-tensor-categories p.222 -/
def mulQuadraticForms (A M : Type*) [CommGroup A] [CommGroup M] : Subgroup (A → M) where
  carrier := {q | (∀ a, q a⁻¹ = q a) ∧ ∀ a b d, q (a * b * d) / (q (a * b) * q d) =
    q (a * d) / (q a * q d) * (q (b * d) / (q b * q d))}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ => by simp⟩
  mul_mem' := fun {q r} hq hr => ⟨fun a => by simp only [Pi.mul_apply, hq.1, hr.1],
    fun a b d => by
      have e := congrArg Additive.ofMul (congrArg₂ (· * ·) (hq.2 a b d) (hr.2 a b d))
      apply Additive.ofMul.injective
      simp only [Pi.mul_apply, ofMul_mul, ofMul_div] at e ⊢
      linear_combination (norm := abel) e⟩
  inv_mem' := fun {q} hq => ⟨fun a => by simp only [Pi.inv_apply, hq.1],
    fun a b d => by
      have e := congrArg Additive.ofMul (hq.2 a b d)
      apply Additive.ofMul.injective
      simp only [Pi.inv_apply, ofMul_mul, ofMul_div, ofMul_inv] at e ⊢
      linear_combination (norm := abel) -e⟩
