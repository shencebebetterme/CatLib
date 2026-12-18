/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:55:42 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Transfer

/-! # Lifting the four unipotent directions over the residue field of order three -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped commutatorElement
open MulAut

variable {E : Type*} {G : Type} [Group E] [Group G]

theorem fix_of_commute {x y : E} (h : Commute x y) : conj x y = y :=
  by rw [conj_apply,h.eq,mul_assoc,mul_inv_cancel,mul_one]

theorem fix_center {z : E} (hz : z ∈ center E) (x : E) : conj x z = z :=
  fix_of_commute (mem_center_iff.mp hz x)

theorem commute_of_diff {x y z : E} (d : x * y⁻¹ ∈ center E) (h : Commute y z) :
    Commute x z := by
  simpa using (show Commute (x * y⁻¹) z from (mem_center_iff.mp d z).symm).mul_left h

/-- Swapping two commuting images by conjugation reverses the central
commutator. For lifts of order three it must vanish. -/
theorem commute_swap {s x y : E} (hs : conj s x = y) (hs' : conj s y = x)
    (hc : ⁅x,y⁆ ∈ center E) (hx : x^3 = 1) : Commute x y := by
  have e := fix_center hc s
  rw [map_commutatorElement, hs, hs', ← commutatorElement_inv] at e
  have h2 : ⁅x,y⁆ ^ 2 = 1 := by rw [sq, ← inv_eq_iff_mul_eq_one]; exact e
  have h3 : ⁅x,y⁆ ^ 3 = 1 := by
    rw [Commute.commutatorElement_pow_left
      (show Commute x ⁅x,y⁆ from mem_center_iff.mp hc x), hx]
    simp
  rw [pow_succ,h2,one_mul] at h3
  exact commutatorElement_eq_one_iff_commute.mp h3

/-- A normalised orbit of the four projective directions. -/
structure Orbit (s t u v w z : E) : Prop where
  su : conj s u = v
  sv : conj s v = u
  sw : conj s w = z
  sz : conj s z = w
  tu : conj t u = u
  tv : conj t v = w
  tw : conj t w = z
  tz : conj t z = v
  uv : Commute u v
  uw : Commute u w
  vw : Commute v w
  cube : u^3 = 1
  prod : u*v*w*z = 1

theorem lift_orbit (f : E →* G) (cent : ∀ x, f x = 1 → x ∈ center E)
    {s t u v w z : E} (rel : f (s^2) = f ((s*t)^3))
    (su : conj s u = v) (tu : conj t u = u)
    (tv : conj t v = w) (tw : conj t w = z)
    (hu : u^3 = 1) (comm : Commute (f u) (f v)) (prod : f (u*v*w*z) = 1)
    (diff : ∃ m : ℕ, u * (t^m)⁻¹ ∈ center E) :
    ∃ a b c d : E, Orbit s t a b c d ∧ f a = f u ∧ f b = f v ∧ f c = f w := by
  have st : Commute (s^2) (s*t) :=
    commute_of_diff (center_diff f cent rel) ((Commute.refl _).pow_left 3)
  have ss : Commute (s^2) s := (Commute.refl _).pow_left 2
  have ct : Commute (s^2) t := by simpa using ss.inv_right.mul_right st
  obtain ⟨m,hm⟩ := diff
  have cu := (commute_of_diff hm (ct.pow_right m).symm).symm
  have cv : Commute (s^2) v := by
    rw [← su,conj_apply]
    exact (ss.mul_right cu).mul_right ss.inv_right
  have cw : Commute (s^2) w := by
    rw [← tv,conj_apply]
    exact (ct.mul_right cv).mul_right ct.inv_right
  have sv : conj s v = u := by
    simpa only [sq,map_mul,MulAut.mul_apply,su] using fix_of_commute cu
  have uv := commute_swap su sv (cent _ (by rw [map_commutatorElement,comm.commutator_eq])) hu
  have uw := uv.map (conj t)
  rw [tu,tv] at uw
  have uz := uw.map (conj t)
  rw [tu,tw] at uz
  let p := u*v*w*z
  have hp : p ∈ center E := cent _ prod
  have vp : Commute v (w*z) := by
    have c : Commute v p := mem_center_iff.mp hp v
    simpa [p,mul_assoc] using (uv.symm.mul_right (Commute.refl v)).inv_right.mul_right c
  have tz : conj t z = v := by
    have e := fix_center hp t
    simp only [p,map_mul,tu,tv,tw] at e
    apply mul_left_cancel (a := u*w*z)
    rw [e,mul_assoc (u*v),mul_assoc u,vp.eq]
    simp only [mul_assoc]
  have sw : conj s w = z := by
    have cu' : Commute ((s*t)^3) u := commute_of_diff
      (center_diff f cent rel.symm) cu
    have e := fix_of_commute cu'
    rw [pow_succ,sq] at e
    simp only [map_mul,MulAut.mul_apply,tu,su,tv] at e
    apply (conj t).injective
    apply (conj s).injective
    rw [e,tz,sv]
  have sz : conj s z = w := by
    simpa only [sq,map_mul,MulAut.mul_apply,sw] using fix_of_commute cw
  have vw := uz.map (conj s)
  rw [su,sz] at vw
  have vz := uw.map (conj s)
  rw [su,sw] at vz
  have wz := vw.map (conj t)
  rw [tv,tw] at wz
  have hv : v^3 = 1 := by rw [← su,← map_pow,hu,map_one]
  have hw : w^3 = 1 := by rw [← tv,← map_pow,hv,map_one]
  have hz : z^3 = 1 := by rw [← tw,← map_pow,hw,map_one]
  have hp3 : p^3 = 1 := by
    rw [show p = u*v*w*z from rfl,((uz.mul_left vz).mul_left wz).mul_pow,
      (uw.mul_left vw).mul_pow,uv.mul_pow,hu,hv,hw,hz]
    simp
  let q := p⁻¹
  have hq : q ∈ center E := (center E).inv_mem hp
  have hq3 : q^3 = 1 := by simp [q,inv_pow,hp3]
  have cq (x : E) : Commute x q := mem_center_iff.mp hq x
  have fq : f q = 1 := by rw [show q = p⁻¹ from rfl,map_inv,show f p = 1 from prod,inv_one]
  refine ⟨u*q,v*q,w*q,z*q,?_,by simp [fq],by simp [fq],by simp [fq]⟩
  have aux {a b : E} (hab : Commute a b) : Commute (a*q) (b*q) :=
    (hab.mul_right (cq a)).mul_left ((cq b).symm.mul_right (Commute.refl _))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,aux uv,aux uw,aux vw,?_,?_⟩
  all_goals try solve | simp only [map_mul,fix_center hq,su,sv,sw,sz,tu,tv,tw,tz]
  · rw [(cq u).mul_pow,hu,hq3,one_mul]
  · have pair (x y : E) : x*q*(y*q) = x*y*q^2 := by
      rw [sq,mul_assoc,← mul_assoc q,(cq y).symm.eq]; simp only [mul_assoc]
    rw [pair, mul_assoc _ (q^2), ← mul_assoc (q^2), ((cq w).pow_right 2).symm.eq,
      mul_assoc w,← pow_succ,hq3,mul_one,← mul_assoc]
    exact mul_inv_cancel p

end CatLib.CubicMultiplier
