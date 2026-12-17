/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:46:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralAlgebraPoint

/-! # Stabilizers of graded points

Let H be the stabilizer of the degree-one character. For x ∈ H, apply
the character to r_x(v_a w_{a⁻¹}). The product factors, so the transported
functional on L_a is a nonzero multiple of χ_a. This recovers R without
choosing a common basis of all the homogeneous spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory GradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)}
  (n : IsNormalizedAssociator ω)
local notation "θ" => doubleTheta ω
local notation "Γ" => conjugationCochain ω
local notation "r" => centralTransport L

include n in
/-- On the neutral fibre the projective multiplier θ₁(x,y) disappears. -/
theorem neutral_comp (x y : G) (v : fiber L 1) :
    r y (show 1*y=y*1 by simp) (r x (show 1*x=x*1 by simp) v) =
      r (x*y) (show 1*(x*y)=(x*y)*1 by simp) v := by
  rw [centralTransport_comp L x y _ _ v (by simp)]
  simp [doubleTheta,n.left,n.middle,n.right]

namespace GradedPoint
variable [MonObj L] (B : GradedPoint L)
variable {x a b : G}

/-- H is the stabilizer of χ₁ under precomposition by G. -/
def stabilizer : Subgroup G where
  carrier := {x | ∀ v, B.eval 1 (r x (show 1*x=x*1 by simp) v) = B.eval 1 v}
  one_mem' := fun v => congrArg (B.eval 1) (transport_one L n _ v)
  mul_mem' := by
    intro x y hx hy v
    rw [← neutral_comp n x y,hy,hx]
  inv_mem' := by
    intro x hx v
    have e := hx (r x⁻¹ (show 1*x⁻¹=x⁻¹*1 by simp) v)
    rw [neutral_comp n] at e
    simpa only [inv_mul_cancel,transport_one L n] using e.symm

theorem mem_stabilizer : x ∈ B.stabilizer n ↔
    ∀ v, B.eval 1 (r x (show 1*x=x*1 by simp) v) = B.eval 1 v := Iff.rfl

variable [Finite G]

/-- Braided commutativity implies F ≤ H. Test e₁v_a = v_a r_a(e₁) against χ. -/
theorem support_le [IsCommMonObj L] : B.support ≤ B.stabilizer n := by
  intro a ha u
  obtain ⟨v,hv⟩ := B.exists_one ha
  have eq := congrArg (B.eval _) (gradedMul_comm L (show 1*a=a*1 by simp) u v)
  rw [B.mul,B.mul,B.unit_symm,hv,mul_one,mul_one] at eq
  exact (mul_left_cancel₀ (B.weight _ _).ne_zero eq).symm

omit [Finite G] in
theorem inverse_degree {x a b : G} (p : a*x=x*b) : a⁻¹*x=x*b⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,p,mul_inv_cancel_right]

omit [Finite G] in
/-- Invariance of the pairing of degrees a and a⁻¹, with the Γ correction. -/
theorem eval_pair (hx : x ∈ B.stabilizer n) (p : a*x=x*b)
    (v : fiber L a) (w : fiber L a⁻¹) :
    (Γ x a a⁻¹ : k) * ((B.weight b b⁻¹ : k) *
        B.eval b (r x p v) * B.eval b⁻¹ (r x (inverse_degree p) w)) =
      (B.weight a a⁻¹ : k) * B.eval a v * B.eval a⁻¹ w := by
  have e := B.mem_stabilizer n |>.mp hx (gradedMul L (mul_inv_cancel a) v w)
  have tr := transport_gradedMul L x p (inverse_degree p) (by simp) (mul_inv_cancel a)
    (mul_inv_cancel b) v w
  rw [tr,map_smul,B.mul,B.mul,smul_eq_mul] at e
  exact e

/-- On active degrees, χ_b ∘ r_x = R(x,a)χ_a for b = x⁻¹ax and x ∈ H. -/
theorem exists_multiplier (hx : x ∈ B.stabilizer n) (ha : a ∈ B.support) (p : a*x=x*b) :
    ∃ u : kˣ, ∀ v, B.eval b (r x p v) = (u : k) * B.eval a v := by
  obtain ⟨v,hv⟩ := B.exists_one ha
  obtain ⟨w,hw⟩ := B.exists_one (B.support.inv_mem ha)
  let D := (Γ x a a⁻¹ : k) * (B.weight b b⁻¹ : k) * B.eval b⁻¹ (r x (inverse_degree p) w)
  have pair (z : fiber L a) :
      D * B.eval b (r x p z) = (B.weight a a⁻¹ : k) * B.eval a z := by
    have e := B.eval_pair n hx p z w
    rw [hw,mul_one] at e
    rw [← e]
    dsimp only [D]
    ac_rfl
  have e := pair v
  rw [hv,mul_one] at e
  have nz : D * B.eval b (r x p v) ≠ 0 := e ▸ (B.weight a a⁻¹).ne_zero
  refine ⟨Units.mk0 _ (right_ne_zero_of_mul nz),fun z => ?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
  change _ = D * (B.eval b (r x p v) * B.eval a z)
  rw [pair,← mul_assoc,e]

theorem conjugate_support (hx : x ∈ B.stabilizer n) (ha : a ∈ B.support) (p : a*x=x*b) :
    b ∈ B.support := by
  obtain ⟨u,hu⟩ := B.exists_multiplier n hx ha p
  obtain ⟨v,hv⟩ := B.exists_one ha
  exact ⟨r x p v,by rw [hu,hv,mul_one]; exact u.ne_zero⟩

/-- The support F is normalized by the stabilizer H. -/
theorem normal (x : B.stabilizer n) (a : B.support) : x.val*a.val*x.val⁻¹ ∈ B.support :=
  B.conjugate_support n ((B.stabilizer n).inv_mem x.property) a.property
    (by simp [← mul_assoc])

/-- The scalar of right transport on the one-dimensional quotient at a. -/
def multiplier (x : B.stabilizer n) (a : B.support) : kˣ :=
  (B.exists_multiplier n x.property a.property (ConjugationAction.target_eq _ _)).choose

theorem eval_transport (x : B.stabilizer n) (a : B.support) (p : a.val*x.val=x.val*b)
    (v : fiber L a.val) :
    B.eval b (r x p v) = (B.multiplier n x a : k) * B.eval a v := by
  have eq := rightConjugation_target p
  subst b
  exact (B.exists_multiplier n x.property a.property (ConjugationAction.target_eq _ _)).choose_spec v

/-- Applying χ to r_y r_x recovers the projective action equation. -/
theorem multiplier_comp (x y : B.stabilizer n) (a b : B.support)
    (p : a.val*x.val=x.val*b.val) :
    B.multiplier n x a * B.multiplier n y b =
      θ a x y * B.multiplier n (x*y) a := by
  obtain ⟨v,hv⟩ := B.exists_one a.property
  have q := ConjugationAction.target_eq b.val y.val
  have t : a.val*(x*y).val=(x*y).val*rightConjugation y.val b.val := by
    rw [Subgroup.coe_mul,← mul_assoc,p,mul_assoc,q,mul_assoc]
  have e := congrArg (B.eval _) (centralTransport_comp L x y p q v t)
  erw [B.eval_transport n y b q,B.eval_transport n x a p,map_smul,
    B.eval_transport n (x*y) a t,hv,mul_one,mul_one,smul_eq_mul,mul_comm] at e
  exact Units.ext e

/-- Applying χ to r_x(uv) recovers equivariance of the product. -/
theorem multiplier_product (x : B.stabilizer n) (a b d e : B.support)
    (p : a.val*x.val=x.val*d.val) (q : b.val*x.val=x.val*e.val) :
    B.weight a b * B.multiplier n x (a*b) =
      Γ x a b * (B.multiplier n x a * B.multiplier n x b * B.weight d e) := by
  obtain ⟨v,hv⟩ := B.exists_one a.property
  obtain ⟨w,hw⟩ := B.exists_one b.property
  have t : (a*b).val*x.val=x.val*(d.val*e.val) := by
    rw [Subgroup.coe_mul,mul_assoc,q,← mul_assoc,p,mul_assoc]
  have eq := congrArg (B.eval _) (transport_gradedMul L x p q t rfl rfl v w)
  erw [B.eval_transport n x (a*b) t, B.mul,map_smul,B.mul,
    B.eval_transport n x a p,B.eval_transport n x b q,hv,hw,smul_eq_mul] at eq
  simp only [mul_one] at eq
  apply Units.ext
  simp only [Units.val_mul]
  rw [mul_comm (B.weight a b : k), eq]
  ac_rfl

variable [IsCommMonObj L]

/-- Braided commutativity determines the multiplier on F × F. -/
theorem multiplier_comm (a b d : B.support) (p : a*b=b*d) :
    B.weight a b = B.multiplier n (Subgroup.inclusion (B.support_le n) b) a * B.weight b d := by
  obtain ⟨v,hv⟩ := B.exists_one a.property
  obtain ⟨w,hw⟩ := B.exists_one b.property
  have q : a.val*b.val=b.val*d.val := congrArg Subtype.val p
  have eq := congrArg (B.eval _) (gradedMul_comm L q v w)
  erw [B.mul,B.mul,B.eval_transport n (Subgroup.inclusion (B.support_le n) b) a q,
    hv,hw] at eq
  simp only [mul_one] at eq
  exact Units.ext (eq.trans (mul_comm _ _))

/-- Recover (H,F,γ,ε) from χ. Here H = Stab(χ₁), F = supp χ and
the right action R is read off from χ_{aˣ} r_x = R(x,a) χ_a. -/
def datum : TwistedEtaleDatum ω where
  H := B.stabilizer n
  F := B.support
  le := B.support_le n
  normal := B.normal n
  γ a b := B.weight a b
  assoc := B.cochain
  R := B.multiplier n
  action := B.multiplier_comp n
  product := B.multiplier_product n
  comm := B.multiplier_comm n

end GradedPoint
end CatLib.TwistedGradedVec
