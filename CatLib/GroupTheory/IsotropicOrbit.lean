/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:26:29 +08:00
-/
module

public import CatLib.GroupTheory.QuadraticDefect

/-! # Isotropic orbits under the isometries of a polarization -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [CommGroup G] [Fintype G]
  (q : quadraticForms G kˣ)
local notation "b" => bilinear q
set_option maxHeartbeats 520000

section
omit [Fintype G]
variable {v : G} (sq : v * v = 1)

include sq in
theorem sign_of_square (x : G) : b v x = 1 ∨ b v x = -1 := by
  have e : b v x ^ 2 = 1 := by
    rw [pow_two,← MonoidHom.mul_apply,← map_mul,sq,map_one,MonoidHom.one_apply]
  exact (sq_eq_one_iff.mp (show (b v x : k)^2 = 1 by rw [← Units.val_pow_eq_pow_val,e]; rfl)).imp
    Units.ext Units.ext

/-- The transvection in an isotropic or fermionic involution. -/
def flip (v : G) (x : G) : G := if b v x = 1 then x else v*x

include sq in
def transvection (diag : b v v = 1) : G ≃* G := by
  have inv : Function.Involutive (flip q v) := by
    intro x
    by_cases h : b v x = 1
    · simp [flip,h]
    simp [flip,h,map_mul,diag,← mul_assoc,sq]
  refine { inv.toPerm with map_mul' := ?_ }
  intro x y
  change flip q v (x*y) = flip q v x * flip q v y
  rcases sign_of_square q sq x with ex|ex <;>
    rcases sign_of_square q sq y with ey|ey <;>
    simp [flip,map_mul,ex,ey] <;> try ac_rfl
  all_goals
    split_ifs <;> simp_all [mul_mul_mul_comm v x v y]

theorem transvection_orthogonal (neg : q.val v = -1) (h : v*v = 1) :
    ∃ e : orthogonal q.val, ∀ x, e.val x = flip q v x := by
  have diag : b v v = 1 := by rw [bilinear_self,neg,neg_mul_neg,one_mul]
  refine ⟨⟨transvection q h diag,fun x => ?_⟩,fun x => rfl⟩
  change q.val (flip q v x) = _
  unfold flip
  split
  · rfl
  · next ne => rw [q_mul,neg,(sign_of_square q h x).resolve_left ne]; simp

end

variable [CharZero k]

/-- A polarization isometry followed by one isotropic transvection
preserves the quadratic form. -/
theorem correct (nd : Function.Injective (bilinear q)) (f : G → G)
    (h : ∀ x y, b (f x) (f y) = b x y) :
    ∃ (v : G) (e : orthogonal q.val), v*v = 1 ∧ q.val v = 1 ∧
      ∀ x, e.val x = f (flip q v x) := by
  obtain ⟨g,rfl'⟩ := bilinear_equiv q nd f h
  have hg : ∀ x y, b (g x) (g y) = b x y := by simpa only [rfl'] using h
  obtain ⟨v,s,t,r⟩ := defect q nd g hg
  have diag : b v v = 1 := by rw [bilinear_self,t,one_mul]
  let u := transvection q s diag
  refine ⟨v,⟨u.trans g,fun x => ?_⟩,s,t,fun x => rfl' _⟩
  change q.val (g (flip q v x)) = _
  rw [r]
  unfold flip
  split
  · next e => rw [e,one_mul]
  · next ne =>
    rw [q_mul,map_mul,diag,t,(sign_of_square q s x).resolve_left ne]
    simp

/-- A nontrivial orthogonally invariant isotropic subgroup contains
a nontrivial orbit for the entire group of bilinear isometries. -/
theorem isotropic_orbit (nd : Function.Injective (bilinear q)) (P : G → Prop)
    (orth : ∀ e : orthogonal q.val, ∀ x, P x → P (e.val x))
    (isotr : ∀ x y, P x → P y → b x y = 1)
    (even : ∀ x, P x → q.val x = 1) (square : ∀ x, P x → P (x*x))
    (a : G) (ha : P a) (ne : a ≠ 1) :
    ∃ x, x ≠ 1 ∧ ∀ f : G → G, (∀ y z, b (f y) (f z) = b y z) → P (f x) ∧ q.val (f x) = 1 := by
  suffices ∃ x, x ≠ 1 ∧ P x ∧ ∀ v, v*v = 1 → q.val v = 1 → b v x = 1 by
    obtain ⟨x,n,p,test⟩ := this
    refine ⟨x,n,fun f h => ?_⟩
    obtain ⟨v,e,s,t,r⟩ := correct q nd f h
    have i := orth e x p
    rw [r,flip,ite_eq_left (test v s t)] at i
    exact ⟨i,even _ i⟩
  by_cases s : a*a = 1
  · refine ⟨a,ne,ha,fun v sv tv => ?_⟩
    by_contra n
    have t : q.val (v*a) = -1 := by
      rw [q_mul,tv,even a ha,one_mul,mul_one,(sign_of_square q sv a).resolve_left n]
    obtain ⟨e,r⟩ := transvection_orthogonal q t (by rw [mul_mul_mul_comm,sv,s,one_mul])
    have p := orth e a ha
    rw [r,flip,map_mul,MonoidHom.mul_apply,isotr _ _ ha ha,mul_one,ite_eq_right n,
      mul_assoc,s,mul_one] at p
    exact n (isotr _ _ p ha)
  · refine ⟨a*a,s,square _ ha,fun v sv _ => ?_⟩
    rw [map_mul,← MonoidHom.mul_apply,← map_mul,sv,map_one,MonoidHom.one_apply]

end CatLib.PointedPicard
