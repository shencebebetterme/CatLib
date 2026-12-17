/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:46:12 +08:00
-/
module

public import CatLib.GroupTheory.AffineSymplectic
public import CatLib.GroupTheory.TransvectionObstruction

/-! # Nonvanishing of the affine symplectic extension class -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
open SemidirectProduct Isocategorical
namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic
local notation "G" => p.affine
local notation "A" => p.translations

def linearPart : (Sp) →* ((G) ⧸ p.datum.A) := p.datum.q.comp inr

variable [Finite V] (S : p.datum.System)
local notation "D" => p.datum
local notation "Q" => p.linearPart
local notation "X" => p.character

omit [Finite V] in
theorem linear_char (g : Sp) (x : V) :
    (D).act (Q g) (X x) = X (g.val x) := p.act_character (inr g) x

def factor (g h : Sp) := S.correction (Q g) (Q h)

theorem factor_law (g h : Sp) (x : V) :
    X ((g*h).val x) (p.factor S g h) =
      S.u (Q g) (X (h.val x)) * S.u (Q h) (X x) / S.u (Q (g*h)) (X x) := by
  rw [← linear_char,map_mul (Q),factor,Datum.System.correction_spec,linear_char]

def lifted (d : (Sp) → (D).A) (hd : ∀ g h, d (g*h) =
    p.factor S g h * ((D).action (Q g) (d h) * d g)) : p.Lift where
  j x y := S.j (X x) (X y)
  skew x y := by
    have e := S.skew (X x) (X y)
    change X y (p.line (p.character.symm (p.character x))) = _ at e
    rw [MulEquiv.symm_apply_apply,p.eval,p.sym] at e
    exact e
  u g x := S.u (Q g) (X x) * X (g.val x) (d g)
  unit x := by
    have e := hd 1 1
    simp only [factor,one_mul,map_one,Datum.System.one_correction,MulAut.one_apply] at e
    have t : d 1 = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
    rw [t,map_one,S.unit,map_one,mul_one]
  law g x y := by
    rw [map_mul (X),map_mul g.val,map_mul (X),MonoidHom.mul_apply,
      mul_mul_mul_comm (S.u (Q g) (X x)),mul_div_mul_right_eq_div,S.law,linear_char,linear_char]
  comp g h x := by
    rw [hd,map_mul (X _),p.factor_law,map_mul (X _)]
    have e : X ((g*h).val x) ((D).action (Q g) (d h)) = X (h.val x) (d h) := by
      rw [← (D).act_apply (Q g) (X (h.val x)) (d h),linear_char]
      rfl
    rw [e,← mul_assoc,mul_div_cancel,mul_mul_mul_comm]
    change _ * (_ * X (g.val (h.val x)) _) = _
    ac_rfl

theorem nonsplit (big : 4 < Nat.card V) (d : (Sp) → (D).A) :
    ¬ ∀ g h, d (g*h) = p.factor S g h * ((D).action (Q g) (d h) * d g) :=
  fun hd => (p.no_lift big).false (p.lifted S d hd)


local instance : CommGroup p.translations :=
  { (inferInstance : Group p.translations) with mul_comm := mul_comm' }

theorem factor_cocycle : IsTwistedTwoCocycle ((D).action.comp (Q)) (p.factor S) := by
  intro g h k
  unfold factor
  rw [map_mul (Q),map_mul (Q)]
  exact S.cocycle _ _ _

/-- Etingof–Gelaki Theorem 4.1, with coefficients in the translations. -/
theorem nonzero_class (big : 4 < Nat.card V) :
    (p.factor_cocycle S).cohomologyClass ≠ 0 := by
  let z : (Sp) → (Sp) → (D).A := fun _ _ => 1
  have c : IsTwistedTwoCocycle ((D).action.comp (Q)) z := by
    intro g h k
    simp [z]
  have zero : c.cohomologyClass = 0 := by
    have eq := c.cohomologyClass_mul c c (show z = z*z by funext a b; simp [z])
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  intro h
  obtain ⟨d,hd⟩ := (c.cohomologyClass_eq_iff (p.factor_cocycle S)).mp (zero.trans h.symm)
  exact p.nonsplit S big d fun g k => (one_mul _).symm.trans (hd g k)

end BinarySymplectic
end CatLib
