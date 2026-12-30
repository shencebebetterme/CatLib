/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:35:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerAutomorphism

/-! # Arithmetic maps between marked geometric groups

A continuous geometric map commuting with one Frobenius commutes with
the whole procyclic action. Its extension to the arithmetic groups is
canonical and commutes with the sections. This works simultaneously
for all finite extensions of the field of constants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {P B : Type} [Group P] [Group B] [TopologicalSpace P] [TopologicalSpace B]
  {s : P →* B} {φ : P ≃ₜ* P} {ψ : B ≃ₜ* B} {q : ℕ} {D : Set P}

theorem commute_power (h : ∀ x, s (φ x) = ψ (s x)) (e : ℕ) (x : P) :
    s (frobeniusPower φ e x) = frobeniusPower ψ e (s x) := by
  induction e generalizing x with
  | zero => rfl
  | succ n ih =>
    change s (frobeniusPower φ n (φ x)) = frobeniusPower ψ n (ψ (s x))
    rw [ih,h]

namespace ArithmeticAction

variable (A : ArithmeticAction φ) (U : ArithmeticAction ψ)

def lift := A.sectionMap frobenius

theorem conjugate (x : P) :
    A.embed (φ x) = A.lift * A.embed x * A.lift⁻¹ := by
  unfold lift
  rw [← map_inv]
  have e : φ x = A.act frobenius x := by rw [A.gen]; rfl
  rw [e]
  exact SemidirectProduct.inl_aut frobenius x

theorem peripheral (h : MeridianAction φ D q) :
    A.inclusion.Peripheral A.lift D q := by
  intro x hx
  obtain ⟨b,hb⟩ := h x hx
  refine ⟨b,A.inclusion.injective ?_⟩
  rw [A.inclusion.conjugate,← A.conjugate,hb]

variable [T2Space B]

theorem compatible (c : Continuous s) (h : ∀ x, s (φ x) = ψ (s x)) (z : ProInt) :
    ∀ x, s (A.act z x) = U.act z (s x) := by
  apply proInt_induction (C := fun w => ∀ x, s (A.act w x) = U.act w (s x))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (c.comp (A.cont.comp (continuous_id.prodMk (continuous_const (y := x)))))
      (U.cont.comp (continuous_id.prodMk (continuous_const (y := s x))))
  · intro y
    rw [map_one,map_one]
    rfl
  · intro a b ha hb y
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,ha,hb]
  · intro a ha y
    apply (U.act a).injective
    rw [← ha,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,mul_inv_cancel,
      map_one,map_one]
    rfl
  · intro x
    rw [A.gen,U.gen]
    exact h x

variable (c : Continuous s) (h : ∀ x, s (φ x) = ψ (s x))

def induced : A.Total →* U.Total :=
  SemidirectProduct.map (φ₁ := A.act) (φ₂ := U.act) s (MonoidHom.id ProInt)
    (fun z => MonoidHom.ext (A.compatible U c h z))

theorem induced_continuous : Continuous (A.induced U c h) :=
  continuous_induced_rng.mpr ((c.comp A.continuous_left).prodMk A.continuous_right)

theorem induced_lift : A.induced U c h A.lift = U.lift :=
  SemidirectProduct.map_inr _ _ _ _

theorem square (u : Function.Surjective s) :
    FrobeniusMap A.embed U.embed s (A.induced U c h) :=
  ⟨A.inclusion,U.inclusion,c,A.induced_continuous U c h,u,
    fun _ => SemidirectProduct.map_inl _ _ _ _⟩

end ArithmeticAction

end CatLib.Frobenius.External.Companion
