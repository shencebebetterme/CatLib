/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:41:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenChart

/-! # Extending the power quotient to the arithmetic group

For a lift of Frobenius use the induced conjugation on the geometric
quotient. This produces a surjective arithmetic map. On every curve
the ramification bound costs only the exponent of the finite group
of labels and the power imposed on the ordered loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open NormalExtension
namespace OpenChart
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : Constants P k} {X : OpenChart C D}
  {H : Subgroup P.G} {r : ℕ}

structure Action (X : OpenChart C D) (H : Subgroup P.G) (r : ℕ)
    (φ : X.quotient H r ≃ₜ* X.quotient H r) where
  a : X.A
  degree : X.d a = frobenius
  conjugation : ∀ x y : X.B, X.i y = a * X.i x * a⁻¹ → X.s H r y = φ (X.s H r x)

namespace Action

variable {φ : X.quotient H r ≃ₜ* X.quotient H r} (Y : Action X H r φ)
    (U : ArithmeticAction φ)

theorem extend :
    ∃ j : X.A →* U.Total, Continuous j ∧ (∀ z, U.right (j z) = X.d z) ∧
      j Y.a = U.lift ∧ ∀ x : X.B, j (X.i x) = U.embed (X.s H r x) := by
  have h := FrobeniusExtension.arithmetic U X.continuous_degree Y.degree
    (b := 1) (f := X.s H r) (X.continuous_s H r)
    (fun x y eq => by rw [one_mul,inv_one,mul_one]; exact Y.conjugation x y eq)
  obtain ⟨j,c,d,l,e⟩ := h
  exact ⟨j,c,d,by rw [l,map_one,one_mul],fun x => e x⟩

def j : X.A →* U.Total := (Y.extend U).choose

theorem cont : Continuous (Y.j U) := (Y.extend U).choose_spec.1
theorem right (z) : U.right (Y.j U z) = X.d z := (Y.extend U).choose_spec.2.1 z
theorem lift : Y.j U Y.a = U.lift := (Y.extend U).choose_spec.2.2.1
theorem on_geom (x) : Y.j U (X.i x) = U.embed (X.s H r x) :=
  (Y.extend U).choose_spec.2.2.2 x

theorem onto : Function.Surjective (Y.j U) := by
  intro z
  obtain ⟨g,hg⟩ := X.surjective_degree (U.right z)
  have m : z * (Y.j U g)⁻¹ ∈ U.right.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Y.right,hg,mul_inv_cancel]
  rw [U.ker_right] at m
  obtain ⟨b,hb⟩ := m
  obtain ⟨x,rfl⟩ := X.onto_s H r b
  exact ⟨X.i x*g,by rw [map_mul,Y.on_geom,hb,inv_mul_cancel_right]⟩

theorem square : FrobeniusMap X.i U.embed (X.s H r) (Y.j U) :=
  ⟨X.inclusion,U.inclusion,X.continuous_s H r,Y.cont U,X.onto_s H r,Y.on_geom U⟩

theorem exact : (U.right.comp (Y.j U)).ker = X.i.range := by
  rw [show U.right.comp (Y.j U) = X.d from MonoidHom.ext (Y.right U)]
  exact X.exact_degree

theorem kills (x) (m : x ∈ X.loops H) : Y.j U (X.i (x^r)) = 1 := by
  rw [Y.on_geom,X.kills H r x m,map_one]

theorem orders {m : ℕ} (labels : ∀ b : P.G, b^m ∈ H) :
    P.CurveOrders D ((Y.j U).comp X.π) (m*r) := by
  intro b hb
  obtain ⟨x,hx,e⟩ := X.geometric H (curve_pow hb m) (labels b)
  rw [MonoidHom.comp_apply,pow_mul,map_pow,e,← map_pow]
  exact Y.kills U x hx

end Action
end OpenChart
end CatLib.Frobenius.External.Companion.Affine
