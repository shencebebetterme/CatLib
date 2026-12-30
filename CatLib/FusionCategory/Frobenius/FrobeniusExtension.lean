/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:15:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticSquare

/-! # Extending a geometric map over the field of constants

A map on the geometric group suffices. Only the conjugation action of
one lift of arithmetic Frobenius has to match. The action can differ
by an inner automorphism, accounting for the choice of lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace FrobeniusExtension
variable {G B : Type} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [IsTopologicalGroup G] [IsTopologicalGroup B] [T2Space B]
  [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace B] [TotallyDisconnectedSpace B]
  {d : G →* ProInt} {a : G} {b : B} {f : d.ker →* B}

theorem section_of_lift (c : Continuous d) (ha : d a = frobenius) :
    ∃ s : ProInt →ₜ* G, s frobenius = a ∧ ∀ z, d (s z) = z := by
  obtain ⟨s,h⟩ := extend_compact (zpowersHom _ a)
  have u : s frobenius = a := (h _).trans (zpow_one _)
  refine ⟨s,u,proInt_induction (C := fun z => d (s z) = z)
    (isClosed_eq (c.comp s.continuous) continuous_id) ?_ ?_ ?_ (by rw [u,ha])⟩
  · rw [map_one,map_one]
  · intro z w x y
    rw [map_mul,map_mul,x,y]
  · intro z x
    rw [map_inv,map_inv,x]

omit [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace B]
  [TotallyDisconnectedSpace B] in
theorem compatible {s : ProInt →ₜ* G} {t : ProInt →ₜ* B}
    (ca : s frobenius = a) (cb : t frobenius = b) (cf : Continuous f)
    (h : ∀ x y : d.ker, y.val = a*x.val*a⁻¹ → f y = b*f x*b⁻¹)
    (z : ProInt) (x : d.ker) :
    f (MulAut.conjNormal (s z) x) = t z * f x * (t z)⁻¹ := by
  let u := (MulAut.conjNormal (H := d.ker)).comp s.toMonoidHom
  let v := MulAut.conj.comp t.toMonoidHom
  suffices all : ∀ w : ProInt, ∀ y : d.ker, f (u w y) = v w (f y) from all z x
  apply proInt_induction (C := fun w => ∀ y : d.ker, f (u w y) = v w (f y))
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    have j : Continuous fun w => u w y :=
      continuous_induced_rng.mpr ((s.continuous.mul continuous_const).mul s.continuous.inv)
    exact isClosed_eq (cf.comp j) ((t.continuous.mul continuous_const).mul t.continuous.inv)
  · intro y
    rw [map_one,map_one]
    rfl
  · intro w k hw hk y
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hw,hk]
  · intro w hw y
    apply (v w).injective
    rw [← hw,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,mul_inv_cancel,
      map_one,map_one]
    rfl
  intro y
  change f (MulAut.conjNormal (s frobenius) y) = t frobenius * f y * (t frobenius)⁻¹
  rw [ca,cb]
  exact h _ _ rfl

/-- Extend a homomorphism from the kernel using one compatible pair of lifts. -/
theorem extend (c : Continuous d) (ha : d a = frobenius) (cf : Continuous f)
    {q : B →* ProInt} (e : Continuous q) (hb : q b = frobenius)
    (kg : ∀ x, q (f x) = 1)
    (h : ∀ x y : d.ker, y.val = a*x.val*a⁻¹ → f y = b*f x*b⁻¹) :
    ∃ F : G →* B, Continuous F ∧ (∀ g, q (F g) = d g) ∧
      F a = b ∧ ∀ x : d.ker, F x.val = f x := by
  obtain ⟨s,ca,ds⟩ := section_of_lift c ha
  obtain ⟨t,cb,qt⟩ := section_of_lift e hb
  let l : G → d.ker := fun g => ⟨g * (s (d g))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ds,mul_inv_cancel]⟩
  have cl : Continuous l := continuous_induced_rng.mpr
    (continuous_id.mul (s.continuous.comp c).inv)
  have mul (x y : G) : l (x*y) = l x * MulAut.conjNormal (s (d x)) (l y) := by
    apply Subtype.ext
    change x*y * (s (d (x*y)))⁻¹ = x * (s (d x))⁻¹ *
      (s (d x) * (y * (s (d y))⁻¹) * (s (d x))⁻¹)
    rw [map_mul,map_mul]
    group
  let F : G →* B := {
    toFun := fun g => f (l g) * t (d g)
    map_one' := by
      have one : l 1 = 1 := Subtype.ext (show (1 : G) * (s (d 1))⁻¹ = 1 by
        rw [map_one,map_one,inv_one,one_mul])
      rw [one,map_one,map_one,map_one,mul_one]
    map_mul' := by
      intro x y
      rw [mul,map_mul,compatible ca cb cf h,map_mul,map_mul]
      group }
  refine ⟨F,(cf.comp cl).mul (t.continuous.comp c),fun g => ?_,?_,fun x => ?_⟩
  · change q (f (l g) * t (d g)) = d g
    rw [map_mul,kg,qt,one_mul]
  · have la : l a = 1 := Subtype.ext (show a * (s (d a))⁻¹ = 1 by rw [ha,ca,mul_inv_cancel])
    change f (l a) * t (d a) = b
    rw [la,map_one,ha,cb,one_mul]
  have lx : l x.val = x := Subtype.ext (show x.val * (s (d x.val))⁻¹ = x.val by
    rw [show d x.val = 1 from x.property,map_one,inv_one,mul_one])
  change f (l x.val) * t (d x.val) = f x
  rw [lx,show d x.val = 1 from x.property,map_one,mul_one]

variable {φ : B ≃ₜ* B} (A : ArithmeticAction φ)

/-- Allow an inner correction to the action of the generator. -/
theorem arithmetic (c : Continuous d) (ha : d a = frobenius) (cf : Continuous f)
    (h : ∀ x y : d.ker, y.val = a*x.val*a⁻¹ → f y = b * φ (f x) * b⁻¹) :
    ∃ F : G →* A.Total, Continuous F ∧ (∀ g, A.right (F g) = d g) ∧
      F a = A.embed b * A.lift ∧ ∀ x : d.ker, F x.val = A.embed (f x) := by
  have e : A.right (A.embed b * A.lift) = frobenius := by
    rw [map_mul,show A.right (A.embed b) = 1 from rfl,one_mul]
    rfl
  refine extend c ha (f := A.embed.comp f) (A.continuous_embed.comp cf)
    A.continuous_right e (fun _ => rfl) ?_
  intro x y ey
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,h x y ey,map_mul,map_mul,
    map_inv,A.conjugate,mul_inv_rev]
  group

end FrobeniusExtension
end CatLib.Frobenius.External.Companion
