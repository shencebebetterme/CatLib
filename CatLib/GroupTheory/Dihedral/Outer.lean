/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:19:53 +08:00
-/
module

public import CatLib.GroupTheory.Dihedral.Rotations
public import CatLib.GroupTheory.OuterCohomology

/-! # Outer automorphisms of odd dihedral groups -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup
open scoped Classical
variable {n : ℕ}
local notation "D" => DihedralGroup n

abbrev Signs (n : ℕ) := Subgroup.zpowers (-1 : (ZMod n)ˣ)

def scale (u : (ZMod n)ˣ) : DihedralGroup n → DihedralGroup n
  | r i => r (u*i)
  | sr i => sr (u*i)

theorem scale_mul (u v : (ZMod n)ˣ) (g : D) : scale (u*v) g = scale u (scale v g) := by
  cases g <;> simp [scale,mul_assoc]

@[simp] theorem scale_one (g : D) : scale 1 g = g := by cases g <;> simp [scale]

def dilation : (ZMod n)ˣ →* MulAut (D) :=
  MonoidHom.mk' (fun u => {
    toFun := scale u
    invFun := scale u⁻¹
    left_inv := fun g => by rw [← scale_mul,inv_mul_cancel,scale_one]
    right_inv := fun g => by rw [← scale_mul,mul_inv_cancel,scale_one]
    map_mul' := by rintro (i|i) (j|j) <;> simp [scale,mul_add,mul_sub] })
    (fun u v => MulEquiv.ext (scale_mul u v))

def project : (ZMod n)ˣ →* OuterAut (D) := (outer (D)).comp dilation

theorem ker_project : (project (n := n)).ker = Signs n := by
  apply le_antisymm
  · intro u h
    obtain ⟨g,hg⟩ := (outer_eq_one (dilation u)).mp h
    have e : r (u.val * (1 : ZMod n)) = g * r 1 * g⁻¹ := DFunLike.congr_fun hg (r 1)
    cases g with
    | r i =>
      rw [mul_one,inv_r,r_mul_r,r_mul_r,r.injEq,show i+1 + -i = 1 by abel] at e
      rw [show u = 1 from Units.ext e]
      exact Subgroup.one_mem _
    | sr i =>
      rw [mul_one,inv_sr,sr_mul_r,sr_mul_sr,r.injEq,show i-(i+1) = -1 by abel] at e
      rw [show u = -1 from Units.ext e]
      exact Subgroup.mem_zpowers _
  apply Subgroup.zpowers_le.mpr
  apply (outer_eq_one _).mpr
  refine ⟨sr 0,MulEquiv.ext ?_⟩
  intro x
  change scale _ x = sr 0 * x * (sr 0)⁻¹
  cases x <;> simp [scale]

variable [NeZero n]

theorem rotation_map (odd : Odd n) (p : MulAut (D)) :
    ∃ i : ZMod n, ∀ j, p (r j) = r (i*j) := by
  obtain ⟨i,e⟩ : ∃ i, p (r 1) = r i := by
    have h := p.orderOf_eq (r 1)
    rw [orderOf_r_one] at h
    cases z : p (r 1) with
    | r i => exact ⟨i,rfl⟩
    | sr i =>
      rw [z,orderOf_sr] at h
      exact False.elim ((by decide : ¬ Odd 2) (h.symm ▸ odd))
  refine ⟨i,fun j => ?_⟩
  calc
    _ = p (r 1 ^ j.val) := by simp
    _ = _ := by rw [map_pow,e,r_pow,ZMod.natCast_zmod_val]

theorem lift (odd : Odd n) (p : MulAut (D)) :
    ∃ u : (ZMod n)ˣ, project u = outer (D) p ∧ p (r 1) = r u.val := by
  obtain ⟨i,h⟩ := rotation_map odd p
  obtain ⟨j,g⟩ := rotation_map odd p.symm
  have ij : i*j = 1 := by
    have e := p.apply_symm_apply (r 1)
    rw [g,mul_one,h,r.injEq] at e
    exact e
  let u : (ZMod n)ˣ := ⟨i,j,ij,(mul_comm _ _).trans ij⟩
  obtain ⟨l,t⟩ : ∃ l, p (sr 0) = sr l := by
    cases z : p (sr 0) with
    | sr l => exact ⟨l,rfl⟩
    | r l =>
      have e := p.symm_apply_apply (sr 0)
      rw [z,g] at e
      contradiction
  let v := ZMod.unitOfCoprime 2 odd.coprime_two_left
  let a := -((v⁻¹).val*l)
  have d : -(a+a) = l := by
    rw [← two_mul,← show v.val = 2 by simp [v],show a = -((v⁻¹).val*l) from rfl,mul_neg,neg_neg,
      ← mul_assoc,Units.mul_inv,one_mul]
  have f : p = MulAut.conj (r a) * dilation u := by
    apply MulEquiv.ext
    intro y
    change p y = r a * scale u y * (r a)⁻¹
    cases y with
    | r b =>
      rw [h,scale,inv_r,r_mul_r,r_mul_r,r.injEq]
      change i*b = a + i*b + -a
      abel
    | sr b =>
      rw [show sr b = sr 0 * r b by simp,map_mul,t,h,sr_mul_r,sr_mul_r,scale,inv_r,
        r_mul_sr,sr_mul_r,sr.injEq]
      change l + i*b = i*(0+b) - a + -a
      rw [zero_add,show i*b-a + -a = -(a+a)+i*b by abel,d]
  refine ⟨u,show outer (D) (dilation u) = outer (D) p from ?_,?_⟩
  · rw [f,map_mul,(outer_eq_one _).mpr ⟨_,rfl⟩,one_mul]
  rw [h,mul_one]

theorem surjective (odd : Odd n) : Function.Surjective (project (n := n)) := by
  intro x
  obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := D)).range) x
  obtain ⟨u,e,_⟩ := lift odd p
  exact ⟨u,e⟩

theorem inner (odd : Odd n) (p : MulAut (D)) (h : IsConj (r 1) (p (r 1))) :
    ∃ x : D, p = MulAut.conj x := by
  obtain ⟨u,e,f⟩ := lift odd p
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  rw [← outer_eq_one,← e,← MonoidHom.mem_ker,ker_project]
  rw [f] at hg
  cases g with
  | r i =>
    rw [inv_r,r_mul_r,r_mul_r,r.injEq,show i+1 + -i = 1 by abel] at hg
    rw [show u = 1 from Units.ext hg.symm]
    exact Subgroup.one_mem _
  | sr i =>
    rw [inv_sr,sr_mul_r,sr_mul_sr,r.injEq,show i-(i+1) = -1 by abel] at hg
    rw [show u = -1 from Units.ext hg.symm]
    exact Subgroup.mem_zpowers _

/-- Nikshych–Riepel, Lemma 11.1. -/
def outerEquiv (odd : Odd n) : (ZMod n)ˣ ⧸ Signs n ≃* OuterAut (D) :=
  (QuotientGroup.quotientMulEquivOfEq ker_project.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective project (surjective odd))

end CatLib.Dihedral