/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:59:11 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Infinitesimal
public import CatLib.GroupTheory.CubicMultiplier.Span

/-! # Equivariant splitting over the last congruence kernel at three -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup Matrix CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

open MulAut
variable {E : Type*} [Group E] {m : ℕ}

theorem inversion_relation (R : Type) [CommRing R] :
    inversion R ^ 2 = (inversion R * upper 1) ^ 3 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow,Matrix.SpecialLinearGroup.coe_mul]
  change !![0,(-1:R);1,0]^2 = (!![0,(-1:R);1,0] * !![1,1;0,1])^3
  rw [sq,pow_succ,sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def Rooted {G : Type*} [Group G] (f : E →* G) : Prop :=
  ∀ z : E, f z = 1 → ∃ w : E, f w = 1 ∧ w^3 = z

theorem splitting [NeZero m] (h : 3 ∣ m) (f : E →* SL(2,ZMod (3*m)))
    (sur : Function.Surjective f) (cent : ∀ z, f z = 1 → z ∈ center E) (root : Rooted f) :
    ∃ L : Subgroup E, L.Normal ∧ L.map f = (down m).ker ∧
      ∀ x ∈ L, f x = 1 → x = 1 := by
  obtain ⟨s,hs⟩ := sur (inversion _)
  obtain ⟨t,ht⟩ := sur (upper 1)
  have ht' : f (t^m) = first m := by rw [map_pow,ht,upper_pow,one_mul]; rfl
  have ht3 : f ((t^m)^3) = 1 := by
    rw [map_pow,ht',first,upper_pow,Nat.cast_ofNat,mul_comm (m : ZMod (3*m)),step_zero,upper_zero]
  obtain ⟨q,hq,hq3⟩ := root _ ht3
  let u := t^m*q⁻¹
  have fu : f u = first m := by simp only [u,map_mul,map_inv,hq,ht',inv_one,mul_one]
  have tu : conj t u = u := by
    rw [show u = t^m*q⁻¹ from rfl,map_mul,map_inv,fix_center (cent q hq),
      fix_of_commute ((Commute.refl t).pow_right m)]
  have hu : u^3 = 1 := by
    have c : Commute (t^m) q := mem_center_iff.mp (cent q hq) _
    rw [show u = t^m*q⁻¹ from rfl,c.inv_right.mul_pow,inv_pow,hq3,mul_inv_cancel]
  let v := conj s u
  let w := conj t v
  let z := conj t w
  have fv : f v = second m := by simp only [v,second,conj_apply,map_mul,map_inv,fu,hs]
  have fw : f w = third m := by simp only [w,third,conj_apply,map_mul,map_inv,fv,ht]
  have fz : f z = fourth m := by simp only [z,fourth,conj_apply,map_mul,map_inv,fw,ht]
  have rel : f (s^2) = f ((s*t)^3) := by rw [map_pow,map_pow,map_mul,hs,ht,inversion_relation]
  obtain ⟨a,b,c,d,o,fa,fb,fc⟩ := lift_orbit f cent (u := u) (v := v) (w := w) (z := z)
    rel rfl tu rfl rfl hu (by rw [fu,fv]; exact first_commute h)
    (by rw [map_mul,map_mul,map_mul,fu,fv,fw,fz,four_product h])
    ⟨m,center_diff f cent (fu.trans ht'.symm)⟩
  let L := closure (directions a b c d)
  refine ⟨L,o.normal ?_,?_,?_⟩
  · intro N hn ns nt
    have eq := generators (N.map f) ⟨s,ns,hs⟩ ⟨t,nt,ht⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := (show f x ∈ N.map f by rw [eq]; trivial)
    simpa using N.mul_mem (hn (center_diff f cent he.symm)) hy
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,j,k,rfl⟩ := o.form x hx
      simp only [MonoidHom.mem_ker,map_mul,map_pow,fa,fb,fc,fu,fv,fw]
      simpa only [map_mul,map_pow] using jet_kernel h i j k
    · intro x hx
      obtain ⟨i,j,k,rfl⟩ := kernel_jet h x hx
      have ha : a ∈ L := subset_closure (by simp [directions])
      have hb : b ∈ L := subset_closure (by simp [directions])
      have hc : c ∈ L := subset_closure (by simp [directions])
      exact ⟨_,L.mul_mem (L.mul_mem (L.pow_mem ha i) (L.pow_mem hb j)) (L.pow_mem hc k),
        by simp only [map_mul,map_pow,fa,fb,fc,fu,fv,fw]⟩
  · intro x hx ex
    obtain ⟨i,j,k,rfl⟩ := o.form x hx
    simp only [map_mul,map_pow,fa,fb,fc,fu,fv,fw] at ex
    have e := congrArg Subtype.val ex
    rw [product_val h,Matrix.SpecialLinearGroup.coe_one] at e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := jet_independent e
    simp only [pow_mul,o.cube,o.cubes.1,o.cubes.2,one_pow,one_mul]

end CatLib.CubicMultiplier
