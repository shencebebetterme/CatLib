/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:55:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TrianglePresentation
public import CatLib.FusionCategory.Frobenius.Parabolic
public import CatLib.FusionCategory.Frobenius.InertiaPrimitive

/-! # The tangent constraint from a three-point presentation

Realize an infinitesimal change of one generator by translating its
linear action. If the product changes by a coboundary as well, both
affine transformations satisfy the triangle relations. A peripheral
element has a finite orbit, so its translation part is locally exact.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Sphere groupCohomology Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace AffineTriangle

variable {G : Type} [Group G] (A : Rep.{0} ℂ G) {r : ℕ}

private def shift (g : G) (v : A) : Equiv.Perm A where
  toFun w := A.ρ g w + v
  invFun w := A.ρ g⁻¹ (w-v)
  left_inv w := by dsimp only; rw [add_sub_cancel_right,Representation.inv_self_apply]
  right_inv w := by dsimp only; rw [Representation.self_inv_apply,sub_add_cancel]

private theorem period {g : G} (p : A.ρ (g^r) = 1) (v : A)
    (e : Equiv.Perm A) (he : ∀ w, e w = A.ρ g w + (A.ρ g v - v)) : e^r = 1 := by
  have aux (k : ℕ) (w : A) : (e^k) w = A.ρ (g^k) (w+v) - v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,he,ih,map_sub,pow_succ',map_mul,Module.End.mul_apply]
      abel
  ext w
  rw [aux,p,Module.End.one_apply,add_sub_cancel_right]
  rfl

private def compatible (f : G →* Equiv.Perm A) : Subgroup G where
  carrier := {g | ∀ v, f g v = A.ρ g v + f g 0}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro g h a b v
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,a,b,map_mul,Module.End.mul_apply,map_add]
    rw [a (f h 0),add_assoc]
  inv_mem' := by
    intro g a v
    apply (f g).injective
    have cancel (w : A) : f g ((f g)⁻¹ w) = w := (f g).apply_symm_apply w
    rw [map_inv,cancel,a,map_add,Representation.self_inv_apply,add_assoc,
      ← a,cancel,add_zero]

theorem exact_at (hr : 0 < r) (b : cocycles₁ A) (g : G) (zero : b (g^r) = 0) :
    ∃ v, b g = A.ρ g v - v := by
  let t := ∑ i ∈ Finset.range r, b (g^i)
  have h : A.ρ g t + (r : ℂ) • b g = t := by
    have eq := Finset.sum_range_sub (fun i => b (g^i)) r
    rw [Finset.sum_sub_distrib,zero,pow_zero,cocycles₁_map_one,sub_zero,sub_eq_zero] at eq
    have step (i : ℕ) : b (g^(i+1)) = A.ρ g (b (g^i)) + b g := by
      rw [pow_succ',(mem_cocycles₁_iff b).mp b.2]
    simp only [t,map_sum,Nat.cast_smul_eq_nsmul]
    simpa only [step,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range] using eq
  refine ⟨(r : ℂ)⁻¹ • -t,?_⟩
  rw [map_smul,map_neg,eq_sub_of_add_eq h,neg_sub,← smul_sub,sub_neg_eq_add,sub_add_cancel,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne')]

/-- An affine permutation has a fixed point exactly when its translation
is a coboundary for the linear part. -/
def Fixed {D : Type} (f : Equiv.Perm D) : Prop := ∃ t, f t = t

theorem of_local_actions {S : Set G} (rig : Parabolic S A)
    {x y z : G} (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → z ∈ K → ⊤ ≤ K)
    {i j k : ℕ} (px : A.ρ (x^i) = 1) (py : A.ρ (y^j) = 1) (p : A.ρ ((x*y)^k) = 1)
    (pz : A.ρ z = 1)
    (realize : ∀ X Y : Equiv.Perm A, X^i = 1 → Y^j = 1 → (X*Y)^k = 1 →
      Fixed X → Fixed Y → Fixed (X*Y) →
      ∃ f : G →* Equiv.Perm A, f x = X ∧ f y = Y ∧ f z = 1 ∧
        ∀ g ∈ S, IsOfFinOrder (f g) ∨ Fixed (f g)) :
    LinearMap.range (A.ρ x - 1) ⊓ LinearMap.range (A.ρ (x*y) - 1) ≤
      (LinearMap.ker (A.ρ y - 1)).map (A.ρ x - 1) := by
  rintro u ⟨⟨v,hv⟩,⟨w,hw⟩⟩
  change A.ρ x v - v = u at hv
  change A.ρ (x*y) w - w = u at hw
  let X := shift A x u
  let Y := shift A y 0
  have a : X^i = 1 := period A px v X fun t => by rw [hv]; rfl
  have b : Y^j = 1 := period A py 0 Y fun t => by rw [map_zero,sub_zero]; rfl
  have c : (X*Y)^k = 1 := period A p w (X*Y) fun t => by
    rw [hw,map_mul,Module.End.mul_apply]
    change A.ρ x (A.ρ y t + 0) + u = _
    rw [add_zero]
  have fx : Fixed X := by
    refine ⟨-v,?_⟩
    change A.ρ x (-v) + u = _
    rw [← hv,map_neg]; abel
  have fy : Fixed Y := ⟨0,by change A.ρ y 0 + 0 = _; rw [map_zero,zero_add]⟩
  have ft : Fixed (X*Y) := by
    refine ⟨-w,?_⟩
    change A.ρ x (A.ρ y (-w) + 0) + u = _
    rw [← hw,map_mul,Module.End.mul_apply,add_zero,map_neg,map_neg]; abel
  obtain ⟨f,hx,hy,hz,loc⟩ := realize X Y a b c fx fy ft
  have le : ⊤ ≤ compatible A f := by
    apply gen
    · intro t
      rw [hx]
      change A.ρ x t + u = A.ρ x t + (A.ρ x 0 + u)
      rw [map_zero,zero_add]
    · intro t
      rw [hy]
      change A.ρ y t + 0 = A.ρ y t + (A.ρ y 0 + 0)
      rw [map_zero,zero_add]
    · intro t
      rw [hz,pz,Module.End.one_apply,Equiv.Perm.one_apply,Equiv.Perm.one_apply,add_zero]
  let δ : cocycles₁ A := ⟨fun g => f g 0,(mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul,Equiv.Perm.mul_apply]
    exact le (Subgroup.mem_top g) (f h 0)⟩
  have van := rig δ (fun g hg => by
    rcases loc g hg with per|⟨t,ht⟩
    · obtain ⟨n,hn,e⟩ := per.exists_pow_eq_one
      apply exact_at A hn δ g
      change f (g^n) 0 = 0
      rw [map_pow,e]; rfl
    refine ⟨-t,?_⟩
    have e : f g t = A.ρ g t + f g 0 := le (Subgroup.mem_top g) t
    change f g 0 = _
    rw [ht] at e
    rw [map_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
    exact (sub_eq_of_eq_add' e).symm)
  obtain ⟨t,ht⟩ := (H1π_eq_zero_iff δ).mp van
  have eq (g) : A.ρ g t - t = f g 0 := congrFun ht g
  refine ⟨t,?_,?_⟩
  · change A.ρ y t - t = 0
    rw [eq,hy]
    change A.ρ y 0 + 0 = 0
    rw [map_zero,add_zero]
  · change A.ρ x t - t = u
    rw [eq,hx]
    change A.ρ x 0 + u = u
    rw [map_zero,zero_add]

theorem of_presentation {S : Set G} (rig : Parabolic S A)
    {x y z : G} (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → z ∈ K → ⊤ ≤ K)
    {i j k : ℕ} (px : A.ρ (x^i) = 1) (py : A.ρ (y^j) = 1) (p : A.ρ ((x*y)^k) = 1)
    (pz : A.ρ z = 1)
    (realize : ∀ X Y : Equiv.Perm A, X^i = 1 → Y^j = 1 → (X*Y)^k = 1 →
      ∃ f : G →* Equiv.Perm A, f x = X ∧ f y = Y ∧ f z = 1 ∧
        ∀ g ∈ S, IsOfFinOrder (f g)) :
    LinearMap.range (A.ρ x - 1) ⊓ LinearMap.range (A.ρ (x*y) - 1) ≤
      (LinearMap.ker (A.ρ y - 1)).map (A.ρ x - 1) := by
  apply of_local_actions A rig gen px py p pz
  intro X Y a b c _ _ _
  obtain ⟨f,hx,hy,hz,h⟩ := realize X Y a b c
  exact ⟨f,hx,hy,hz,fun g hg => Or.inl (h g hg)⟩

theorem constraint {S : Set G} (rig : Parabolic S A)
    {x y z : G} (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → z ∈ K → ⊤ ≤ K)
    (hr : 0 < r) (px : A.ρ (x^r) = 1) (py : A.ρ (y^r) = 1) (p : A.ρ ((x*y)^r) = 1)
    (pz : A.ρ z = 1) (q : G →* Ordered r 4)
    (qx : q x = Four.zero r) (qy : q y = Four.one r) (qz : q z = 1)
    (localOrder : ∀ g ∈ S, q g ^ r = 1) :
    LinearMap.range (A.ρ x - 1) ⊓ LinearMap.range (A.ρ (x*y) - 1) ≤
      (LinearMap.ker (A.ρ y - 1)).map (A.ρ x - 1) := by
  apply of_presentation A rig gen px py p pz
  intro X Y a b c
  obtain ⟨F,hF,kF⟩ := (Four.triangle_iff r X Y).mpr ⟨a,b,c⟩
  refine ⟨F.comp q,by rw [MonoidHom.comp_apply,qx,hF],by rw [MonoidHom.comp_apply,qy,kF],
    by rw [MonoidHom.comp_apply,qz,map_one],?_⟩
  intro g hg
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,by
    rw [MonoidHom.comp_apply,← map_pow,localOrder g hg,map_one]⟩

end AffineTriangle
end CatLib.Frobenius
