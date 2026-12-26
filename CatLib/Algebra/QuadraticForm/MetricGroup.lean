/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import CatLib.GroupTheory.MetricGroup.Examples
public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
universe u v

namespace QuadraticMap

variable {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]

/-- A quadratic form on `G` with values in a commutative group `M`, written multiplicatively: a map
`q : G → M` with `q (-g) = q g` whose form `b (g, h) = q (g + h) / (q g * q h)` is multiplicative
in `g`. It is turned into a `ℤ`-quadratic map to `Additive M`, with the same values, whose polar
form is `b`.
See more: dgno-braided-fusion-i p.17 -/
def ofMul (q : G → M) (hneg : ∀ g, q (-g) = q g)
    (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
      q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))) :
    QuadraticMap ℤ G (Additive M) :=
  have hr : ∀ g h₁ h₂, q (g + (h₁ + h₂)) / (q g * q (h₁ + h₂)) =
      q (g + h₁) / (q g * q h₁) * (q (g + h₂) / (q g * q h₂)) := fun g h₁ h₂ => by
    rw [add_comm g, add_comm g, add_comm g, mul_comm (q g), mul_comm (q g), mul_comm (q g)]
    exact hb h₁ h₂ g
  have h0 : q 0 = 1 := by
    have h := hb 0 0 0
    simp only [add_zero] at h
    have h1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    rw [div_eq_one] at h1
    exact (mul_left_cancel ((mul_one (q 0)).trans h1)).symm
  have hdiag : ∀ g, q (g + g) / (q g * q g) = q g * q g := fun g => by
    have h := hr g g (-g)
    simp only [add_neg_cancel, add_zero, h0, hneg, mul_one, div_self', one_div] at h
    exact mul_inv_eq_one.mp h.symm
  have hstep : ∀ g (n : ℕ), q (n • g + g) / (q (n • g) * q g) = (q g * q g) ^ n :=
      fun g n => by
    induction n with
    | zero => simp only [zero_nsmul, zero_add, h0, one_mul, div_self', pow_zero]
    | succ n ih => rw [succ_nsmul, hb, ih, hdiag, pow_succ]
  have hnat : ∀ g (n : ℕ), q (n • g) = q g ^ (n * n) := fun g n => by
    induction n with
    | zero => simp only [zero_nsmul, h0, mul_zero, pow_zero]
    | succ n ih =>
      rw [succ_nsmul, ← div_mul_cancel (q (n • g + g)) (q (n • g) * q g), hstep, ih,
        ← pow_two (q g), ← pow_mul (q g) 2 n, ← pow_succ (q g) (n * n), ← pow_add (q g)]
      congr 1
      ring
  have hz : ∀ (a : ℤ) g, q (a • g) = q g ^ (a * a) := fun a g => by
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, a = n ∨ a = -n := ⟨a.natAbs, Int.natAbs_eq a⟩
    · rw [natCast_zsmul, hnat, ← Nat.cast_mul, zpow_natCast]
    · rw [neg_zsmul, hneg, natCast_zsmul, hnat, neg_mul_neg, ← Nat.cast_mul, zpow_natCast]
  { toFun := fun g => Additive.ofMul (q g)
    toFun_smul := fun a g => by
      show Additive.ofMul (q (a • g)) = (a * a) • Additive.ofMul (q g)
      rw [hz, ofMul_zpow]
    exists_companion' := ⟨(AddMonoidHom.mk' (fun g => (AddMonoidHom.mk'
        (fun h => Additive.ofMul (q (g + h) / (q g * q h))) fun h₁ h₂ =>
          congrArg Additive.ofMul (hr g h₁ h₂)).toIntLinearMap) fun g₁ g₂ => by
        ext h; exact congrArg Additive.ofMul (hb g₁ g₂ h)).toIntLinearMap,
      fun g h => congrArg Additive.ofMul (mul_div_cancel (q g * q h) (q (g + h))).symm⟩ }

/-- A quadratic form is non-degenerate when its polar form `b` has trivial kernel: the
homomorphism sending `g` to `b (g, ·)` is injective.
See more: dgno-braided-fusion-i p.17
Convention: non-degenerate means trivial kernel (only the identity pairs trivially with every element); on a finite group with values in the units of a field this is the same as an isomorphism onto the dual. -/
def PolarNondegenerate (Q : QuadraticMap ℤ G (Additive M)) : Prop :=
  Function.Injective Q.polarBilin

end QuadraticMap

/-- On a finite group, with values in the units of a field, the polar form is injective exactly
when it is bijective onto the homomorphisms to the units. -/
theorem QuadraticMap.polarNondegenerate_iff_bijective_units {A : Type u} [AddCommGroup A]
    [Finite A] {k : Type v} [Field k] (Q : QuadraticMap ℤ A (Additive kˣ)) :
    Q.PolarNondegenerate ↔ Function.Bijective Q.polarBilin :=
  ⟨fun h => MetricGroupExamples.bijective_of_injective h, fun h => h.1⟩

namespace QuadraticMap

/-- An isometry of quadratic forms with multiplicative values is the same as an isomorphism of
the groups, written multiplicatively, that preserves the values. -/
theorem nonempty_isometryEquiv_iff_exists_mulEquiv {A B M : Type*} [AddCommGroup A]
    [AddCommGroup B] [CommGroup M] (Q : QuadraticMap ℤ A (Additive M))
    (Q' : QuadraticMap ℤ B (Additive M)) :
    Nonempty (Q.IsometryEquiv Q') ↔ ∃ e : Multiplicative A ≃* Multiplicative B,
      ∀ g, (Q' (e g).toAdd).toMul = (Q g.toAdd).toMul := by
  refine ⟨fun ⟨φ⟩ => ⟨φ.toLinearEquiv.toAddEquiv.toMultiplicative,
    fun g => congrArg Additive.toMul (φ.map_app g.toAdd)⟩, fun ⟨e, he⟩ => ?_⟩
  exact ⟨⟨(AddEquiv.toMultiplicative.symm e).toIntLinearEquiv,
    fun a => Additive.toMul.injective (he (Multiplicative.ofAdd a))⟩⟩

end QuadraticMap

noncomputable section
namespace CatLib
namespace PreMetricForm
variable {G H k : Type*} [CommGroup G] [Finite G] [CommGroup H] [Finite H] [Field k]
  (Q : PreMetricForm k G)

/-- Additive notation for the same quadratic function. -/
def asQuadraticMap : QuadraticMap ℤ (Additive G) (Additive kˣ) :=
  QuadraticMap.ofMul (fun g => Q.q g.toMul) (fun g => Q.inv g.toMul)
    (fun g h t => Q.polar_mul g.toMul h.toMul t.toMul)

@[simp] theorem asQuadraticMap_apply (g : Additive G) :
    (Q.asQuadraticMap g).toMul = Q.q g.toMul := rfl

@[simp] theorem polarBilin_apply (g h : Additive G) :
    (Q.asQuadraticMap.polarBilin g h).toMul = polarization Q.q g.toMul h.toMul := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, sub_sub]
  rfl

theorem isMetric_iff_injective :
    Q.IsMetric ↔ Function.Injective Q.asQuadraticMap.polarBilin := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h g hg
    apply Additive.toMul.injective
    apply h
    intro t
    refine (Q.polarBilin_apply g (Additive.ofMul t)).symm.trans ?_
    rw [hg]
    rfl
  · intro h g hg
    exact Additive.ofMul.injective (h (Additive.ofMul g) (LinearMap.ext fun t =>
      Additive.toMul.injective ((Q.polarBilin_apply _ t).trans (hg t.toMul))))

/-- Trivial radical and perfect pairing agree over every field. -/
theorem isMetric_iff_bijective :
    Q.IsMetric ↔ Function.Bijective Q.asQuadraticMap.polarBilin :=
  Q.isMetric_iff_injective.trans
    (QuadraticMap.polarNondegenerate_iff_bijective_units Q.asQuadraticMap)

theorem isometry_iff (R : PreMetricForm k H) :
    Nonempty (Q.asQuadraticMap.IsometryEquiv R.asQuadraticMap) ↔
      ∃ e : G ≃* H, ∀ g, R.q (e g) = Q.q g :=
  QuadraticMap.nonempty_isometryEquiv_iff_exists_mulEquiv _ _

end PreMetricForm

end CatLib
