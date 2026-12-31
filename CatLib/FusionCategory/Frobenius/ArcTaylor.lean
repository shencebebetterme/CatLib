/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:16:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformizerTaylor
public import CatLib.FusionCategory.Frobenius.ArcNumerators

/-! # Converting additive arcs over a curve into Taylor expansions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
open External.Companion.Evaluation
variable {E : Type} [Field E] {q : ℕ} {x : E} {o : OrderAt E}
variable {p n : ℕ} [Fact p.Prime] [CharP E p]
local notation "φ₀" => iterateFrobenius E p n
variable {J k : Type} [Field k] {w : J → ℕ}
local notation "R₀" => MvPolynomial J k
variable {z : MvPolynomial J k →+* E}

def Shape (p n : ℕ) (w : J → ℕ) (z : R₀ →+* E) (x : E) : Prop :=
  ∀ i, ∃ c : E, z (MvPolynomial.X i) = c ^ (p^n) + x^(p^(w i))

variable [CharP k p] [PerfectRing k p]

theorem Shape.shift (h : Shape p n w z x) :
    ∃ f : R₀ →+* E, (taylorAlgHom x).toRingHom.comp
      (arc p w ((φ₀).comp f)) = arc p w z := by
  choose a ha using h
  let i := z.comp MvPolynomial.C
  let j := i.comp (iterateFrobeniusEquiv k p n).symm.toRingHom
  have e : (φ₀).comp j = i := by
    ext y
    change i ((iterateFrobeniusEquiv k p n).symm y) ^ (p^n) = _
    rw [← map_pow]
    exact congrArg i ((iterateFrobeniusEquiv k p n).apply_symm_apply y)
  refine ⟨MvPolynomial.eval₂Hom j a,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,arc,MvPolynomial.eval₂Hom_C]
    exact (taylor_C _ _).trans (congrArg C (RingHom.congr_fun e c))
  intro l
  have f (u : k →+* E) (v : J → E) :
      MvPolynomial.eval₂Hom u v (MvPolynomial.X l) = v l := by simp
  have X (r : R₀ →+* E) : arc p w r (MvPolynomial.X l) =
      C (r (MvPolynomial.X l)) + Polynomial.X ^ (p^w l) := by simp [arc]
  rw [RingHom.comp_apply,X,X,RingHom.comp_apply,f,ha]
  change taylor x (C (a l ^ (p^n)) + _) = _
  rw [map_add,taylor_C,taylor_X_pow,add_pow_char_pow,← map_pow,map_add,
    add_assoc,add_comm (Polynomial.X ^ _),← add_assoc]

theorem Shape.polynomial (h : Shape p n w z x) (s : E) (P : R₀[X]) :
    ∃ Q : E[X], taylor x (Q.map φ₀) = numerator p n w z s P := by
  obtain ⟨f,hf⟩ := h.shift
  refine ⟨P.eval₂ (arc p w f) (C s),?_⟩
  rw [← coe_mapRingHom,hom_eval₂,arc_map,coe_mapRingHom,map_C]
  change (taylorAlgHom x).toRingHom _ = _
  rw [hom_eval₂,hf]
  exact congrArg (fun y => eval₂ (arc p w z) y P) (taylor_C x _)

theorem Shape.bound (h : Shape p n w z x) (hx : x ≠ 0) (v : o.v x = 1)
    (P : R₀[X]) {b s : E} (ne : b ≠ 0) (ok : o.AtLeast 0 s)
    (e : eval₂ z (s^(p^n)) P = b^(p^n)*s) {j : ℕ} (lt : j < p^n) :
    ∃ a : E, o.AtLeast 0 a ∧ (numerator p n w z s P).coeff j = b^(p^n) * a := by
  obtain ⟨Q,eq⟩ := h.polynomial s P
  have ev : (Q.map φ₀).eval x = b^(p^n) * s := by
    have t := congrArg (evalRingHom (0:E)) eq
    rw [coe_evalRingHom,taylor_apply,eval_comp,eval_add,eval_C,eval_X,zero_add] at t
    rw [t,numerator,← coe_evalRingHom,hom_eval₂,arc_zero (Fact.out : p.Prime).pos,coe_evalRingHom,eval_C,e]
  rw [← eq]
  exact scaled_taylor hx v Q ne ok ev lt

end CatLib.Frobenius.External.Companion.Affine.Jets
