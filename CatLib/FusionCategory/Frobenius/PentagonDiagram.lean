/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:05:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveEndpoints

/-! # Five diagonal twists

Use cyclic order A, B, C, D, E for the five diagonals. Non-neighbors
commute. The five-endpoint relation is preserved by cyclic rotation
and by exchanging the two strands inside A.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

/-- Five diagonals, with adjacent entries corresponding to crossing chords. -/
@[ext] structure Diagram (G : Type) [Group G] where
  a : G
  b : G
  c : G
  d : G
  e : G
  ac : Commute a c
  bd : Commute b d
  ce : Commute c e
  da : Commute d a
  eb : Commute e b
  rel : Commute (d*b⁻¹*a⁻¹) (c*e⁻¹*a⁻¹)

namespace Diagram
variable (p : Diagram G)

theorem relation {a b c d e : G} (bd : Commute b d) (ce : Commute c e)
    (da : Commute d a) (h : Commute (a⁻¹*d*b⁻¹) (b*e⁻¹*c)) :
    Commute (d*b⁻¹*a⁻¹) (c*e⁻¹*a⁻¹) := by
  have u := h.eq
  rw [mul_assoc _ b⁻¹,← mul_assoc b⁻¹,← mul_assoc b⁻¹,inv_mul_cancel,one_mul] at u
  apply mul_left_cancel (a := b)
  rw [← mul_assoc,← mul_assoc b,← mul_assoc b,bd.eq,mul_inv_cancel_right]
  simp only [mul_assoc] at u ⊢
  rw [← ce.inv_right.eq] at u
  rw [← mul_assoc d, da.inv_right.eq]
  simp only [← mul_assoc] at u ⊢
  rw [u,mul_assoc b,← ce.inv_right.eq,← mul_assoc]

theorem rotate_relation : Commute (p.e*p.c⁻¹*p.b⁻¹) (p.d*p.a⁻¹*p.b⁻¹) := by
  have t := mul_right_cancel (show (p.d*p.b⁻¹*p.a⁻¹*(p.c*p.e⁻¹))*p.a⁻¹ =
    (p.c*p.e⁻¹*p.a⁻¹*(p.d*p.b⁻¹))*p.a⁻¹ from by
      simpa only [mul_assoc] using p.rel.eq)
  have w := congrArg (fun g => p.e*g*p.e) t
  rw [← mul_assoc (p.d*p.b⁻¹*p.a⁻¹),mul_assoc p.e _ p.e,inv_mul_cancel_right] at w
  rw [← mul_assoc p.e (p.c*p.e⁻¹*p.a⁻¹),← mul_assoc p.e (p.c*p.e⁻¹),
    ← mul_assoc p.e p.c,p.ce.symm.eq,mul_inv_cancel_right] at w
  apply mul_left_cancel (a := p.c)
  rw [← mul_assoc,← mul_assoc p.c,← mul_assoc p.c,p.ce.eq,mul_inv_cancel_right]
  rw [← mul_assoc (p.c*p.a⁻¹) p.d,mul_assoc p.c p.a⁻¹ p.d,← p.da.inv_right.eq] at w
  rw [mul_assoc p.e p.b⁻¹,mul_assoc p.d p.a⁻¹,← mul_assoc p.b⁻¹ p.d,p.bd.inv_left.eq]
  have h := congrArg (fun g => g*p.c⁻¹*p.b⁻¹) w
  simpa only [mul_assoc,mul_inv_cancel_left] using h

def rot : Diagram G where
  a := p.b
  b := p.c
  c := p.d
  d := p.e
  e := p.a
  ac := p.bd
  bd := p.ce
  ce := p.da
  da := p.eb
  eb := p.ac
  rel := p.rotate_relation

def turn : Diagram G where
  a := p.a
  b := p.d*p.b⁻¹*p.a⁻¹
  c := p.c
  d := p.d
  e := p.c*p.e⁻¹*p.a⁻¹
  ac := p.ac
  bd := ((Commute.refl _).mul_left p.bd.inv_left).mul_left p.da.symm.inv_left
  ce := ((Commute.refl _).mul_right p.ce.inv_right).mul_right p.ac.symm.inv_right
  da := p.da
  eb := p.rel.symm
  rel := by
    have h {x y : G} (c : Commute x p.a) (d : Commute x y) :
        x*(x*y⁻¹*p.a⁻¹)⁻¹*p.a⁻¹ = p.a*y*p.a⁻¹ := by
      rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc,c.eq,
        mul_assoc p.a,← mul_assoc x y,d.eq,mul_inv_cancel_right]
    rw [h p.da p.bd.symm,h p.ac.symm p.ce]
    exact p.eb.symm.map (MulAut.conj p.a).toMonoidHom

end Diagram

end CatLib.Frobenius.Pentagon
