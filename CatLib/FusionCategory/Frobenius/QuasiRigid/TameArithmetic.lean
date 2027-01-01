/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:15:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameQuotient
public import CatLib.FusionCategory.Frobenius.CurveCompanions

/-! # Extending the tame geometric quotient to the arithmetic group
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.OpenChart
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open NormalExtension
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {D : MvPolynomial J k} {C : Constants P k} {p m e : ℕ}
variable {X : OpenChart C D}

structure TameAction (X : OpenChart C D) (p : ℕ)
    (φ : X.tameGroup p ≃ₜ* X.tameGroup p) where
  a : X.A
  degree : X.d a = frobenius
  conjugation : ∀ x y : X.B, X.i y = a * X.i x * a⁻¹ → X.tameMap p y = φ (X.tameMap p x)

namespace TameAction

variable {φ : X.tameGroup p ≃ₜ* X.tameGroup p} (Y : TameAction X p φ)
    (U : ArithmeticAction φ)

theorem extend :
    ∃ j : X.A →* U.Total, Continuous j ∧ (∀ z, U.right (j z) = X.d z) ∧
      j Y.a = U.lift ∧ ∀ x : X.B, j (X.i x) = U.embed (X.tameMap p x) := by
  have h := FrobeniusExtension.arithmetic U X.continuous_degree Y.degree
    (b := 1) (f := X.tameMap p) (X.tame_continuous p)
    (fun x y eq => by rw [one_mul,inv_one,mul_one]; exact Y.conjugation x y eq)
  obtain ⟨j,c,d,l,e⟩ := h
  exact ⟨j,c,d,by rw [l,map_one,one_mul],fun x => e x⟩

def j : X.A →* U.Total := (Y.extend U).choose

theorem cont : Continuous (Y.j U) := (Y.extend U).choose_spec.1
theorem right (z) : U.right (Y.j U z) = X.d z := (Y.extend U).choose_spec.2.1 z
theorem lift : Y.j U Y.a = U.lift := (Y.extend U).choose_spec.2.2.1
theorem on_geom (x) : Y.j U (X.i x) = U.embed (X.tameMap p x) :=
  (Y.extend U).choose_spec.2.2.2 x

theorem onto : Function.Surjective (Y.j U) := by
  intro z
  obtain ⟨g,hg⟩ := X.surjective_degree (U.right z)
  have m : z * (Y.j U g)⁻¹ ∈ U.right.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Y.right,hg,mul_inv_cancel]
  rw [U.ker_right] at m
  obtain ⟨b,hb⟩ := m
  obtain ⟨x,rfl⟩ := X.tame_onto p b
  exact ⟨X.i x*g,by rw [map_mul,Y.on_geom,hb,inv_mul_cancel_right]⟩

theorem square : FrobeniusMap X.i U.embed (X.tameMap p) (Y.j U) :=
  ⟨X.inclusion,U.inclusion,X.tame_continuous p,Y.cont U,X.tame_onto p,Y.on_geom U⟩

theorem exact : (U.right.comp (Y.j U)).ker = X.i.range := by
  rw [show U.right.comp (Y.j U) = X.d from MonoidHom.ext (Y.right U)]
  exact X.exact_degree

theorem tame : P.TameCurves D p X.π (Y.j U) := by
  intro b m a
  obtain ⟨x,hx,e⟩ := X.geometric ⊤ m (Subgroup.mem_top _)
  rw [e] at a ⊢
  rw [Y.on_geom,tame_kill hx (Primary.subgroup (x := (show X.d.ker from x)) a),map_one]

/-- Descent from the full group to the arithmetic tame group is
equivalent to tameness on curves. -/
theorem ker_le {H : Type} [Group H] {f : X.A →* H}
    (cl : IsClosed (f.ker : Set X.A)) (tame : P.TameCurves D p X.π f) :
    (Y.j U).ker ≤ f.ker := by
  have k : (X.tameMap p).ker ≤ (f.comp X.i).ker := by
    apply wild_le (f := f.comp X.i) (cl.preimage X.inclusion.continuous)
    rintro x ⟨b,m,_,e⟩ a
    rw [MonoidHom.comp_apply,← e]
    exact tame _ m (e.symm ▸ a.map X.i X.inclusion.continuous)
  intro y hy
  have gy : y ∈ (U.right.comp (Y.j U)).ker := by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show Y.j U y = 1 from hy,map_one]
  rw [Y.exact] at gy
  obtain ⟨x,rfl⟩ := gy
  rw [MonoidHom.mem_ker,Y.on_geom] at hy
  exact k (show x ∈ (X.tameMap p).ker from U.inclusion.injective (hy.trans (map_one _).symm))

end TameAction


variable {φ : X.tameGroup p ≃ₜ* X.tameGroup p} (Y : TameAction X p φ)
  (U : ArithmeticAction φ)
  {V K : Type} [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {ρ τ : Representation ℂ U.Total V}

theorem TameAction.descend {σ : Representation ℂ X.A V}
    (c : PlaceContinuous κ σ) (tame : P.TameCurves D p X.π σ.asGroupHom) :
    ∃ τ : Representation ℂ U.Total V, PlaceContinuous κ τ ∧ pull τ (Y.j U) = σ := by
  have cl : IsClosed (σ.asGroupHom.ker : Set X.A) := by
    have e : σ.asGroupHom.ker = σ.ker := Subgroup.ext fun x =>
      ⟨fun h => congrArg Units.val (show σ.asGroupHom x = 1 from h),
        fun h => Units.ext (show σ x = 1 from h)⟩
    rw [e]
    exact c.closed_equal (.const 1)
  obtain ⟨τ,d,l⟩ := Curve.factor (Y.j U) (Y.cont U) (Y.onto U) σ c
    (fun x m => congrArg Units.val (show σ.asGroupHom x = 1 from Y.ker_le U cl tame m))
  exact ⟨τ,d,MonoidHom.ext l⟩

theorem TameAction.transfer_power
    (compare : ∀ b ∈ P.curveInertia D, IsNilpotent (ρ (Y.j U (X.π b)) - 1) ↔
      IsNilpotent (τ (Y.j U (X.π b)) - 1))
    {x : X.tameGroup p} (h : x ∈ X.tameMap p '' X.loops ⊤) (r : ℕ) :
    IsNilpotent (ρ (U.embed (x^r)) - 1) ↔ IsNilpotent (τ (U.embed (x^r)) - 1) := by
  obtain ⟨y,⟨b,m,_,e⟩,rfl⟩ := h
  have a := compare _ (curve_pow m r)
  rwa [map_pow,e,← map_pow,Y.on_geom,map_pow (X.tameMap p)] at a

end CatLib.Frobenius.External.Companion.Affine.OpenChart
