/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:03:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumPlane.Basis

/-! # The central monomials of H(ω,m) -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumPlane
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {n : ℕ} [NeZero n]
variable (d : Data k n)
local notation "Z" => ZMod n
local notation "M" => (d.m.val : ZMod n)
local notation "χ" => d.phase
local notation "A" => Plane d
local notation "x" => gen d Letter.X
local notation "y" => gen d Letter.Y
local notation "g" => gen d Letter.G

open Module

local notation "C" => Subalgebra.center k (Plane d)

private theorem weight (z a : A) (hz : z ∈ C) (s : Index n → Index n)
    (hs : Function.Injective s) (u v : Index n → k)
    (hl : ∀ p, a * basis d p = u p • basis d (s p))
    (hr : ∀ p, basis d p * a = v p • basis d (s p))
    (p : Index n) (hp : (basis d).repr z p ≠ 0) : u p = v p := by
  have calcCoord (F : A →ₗ[k] A) (w : Index n → k)
      (h : ∀ q, F (basis d q) = w q • basis d (s q)) :
      (basis d).coord (s p) (F z) = (basis d).repr z p * w p := by
    conv_lhs => rw [← (basis d).sum_repr z,map_sum,map_sum]
    rw [Finset.sum_eq_single p]
    · simp [-basis_apply,map_smul,h,Basis.coord_apply]
    · intro q _ hq
      simp [-basis_apply,map_smul,h,Basis.coord_apply,hs.ne hq]
    · simp
  apply mul_left_cancel₀ hp
  rw [← calcCoord (LinearMap.mulLeft k a) u hl,← calcCoord (LinearMap.mulRight k a) v hr]
  exact congrArg _ (Subalgebra.mem_center_iff.mp hz a)

def Central (p : Index n) : Prop :=
  p.1 = M*p.2.1 ∧ (p.2.2 = -p.1 ∨ (M = 1 ∧ p.2.1 = -1))

theorem support {z : Plane d} (hz : z ∈ C) (i j r : ZMod n)
    (hp : (basis d).repr z (i,j,r) ≠ 0) : Central d (i,j,r) := by
  have hg := weight d z g hz (fun p => (p.1,p.2.1,p.2.2+1))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp)
    (fun p => χ (p.1-M*p.2.1)) (fun _ => 1)
    (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,g_left])
    (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,g_right,one_smul]) _ hp
  have e : i = M*j := sub_eq_zero.mp ((phase_eq_one d).mp hg)
  refine ⟨e,?_⟩
  change r = -i ∨ (M = 1 ∧ j = -1)
  by_cases hi : i+1 = 0
  · by_cases hj : j+1 = 0
    · have t := eq_neg_of_add_eq_zero_left hj
      rw [t,mul_neg,mul_one] at e
      exact Or.inr ⟨neg_injective (e.symm.trans (eq_neg_of_add_eq_zero_left hi)),t⟩
    have hy := weight d z y hz (fun p => (p.1,p.2.1+1,p.2.2))
      (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp)
      (fun p => χ (M*p.1) * up k p.2.1) (fun p => χ (-(M*p.2.2)) * up k p.2.1)
      (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,y_left,smul_smul])
      (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,y_right,smul_smul]) _ hp
    simp only [up,ite_eq_right hj,mul_one,phase_eq] at hy
    left
    apply d.m.isUnit.mul_right_inj.mp
    rw [mul_neg,hy,neg_neg]
  · have hx := weight d z x hz (fun p => (p.1+1,p.2))
      (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp)
      (fun p => up k p.1) (fun p => χ (p.2.2+M*p.2.1) * up k p.1)
      (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,x_left])
      (by rintro ⟨a,b,c⟩; simp only [basis_apply,normal,x_right,smul_smul]) _ hp
    simp only [up,ite_eq_right hi,mul_one,← e] at hx
    exact Or.inl (eq_neg_of_add_eq_zero_left ((phase_eq_one d).mp hx.symm))

theorem normal_mem {p : Index n} (h : Central d p) : normal d p ∈ C := by
  obtain ⟨i,j,r⟩ := p
  obtain ⟨e,hr⟩ := h
  change i = M*j at e
  change r = -i ∨ (M = 1 ∧ j = -1) at hr
  have comm (l : Letter) : gen d l * mon d i j r = mon d i j r * gen d l := by
    cases l with
    | G => rw [g_left,g_right,e,sub_self,phase_zero,one_smul]
    | X =>
      rw [x_left,x_right]
      rcases hr with rfl | ⟨a,b⟩
      · rw [← e,neg_add_cancel,phase_zero,one_smul]
      · simp [up,e,a,b]
    | Y =>
      rw [y_left,y_right]
      rcases hr with rfl | ⟨_,b⟩
      · rw [mul_neg,neg_neg]
      · simp [up,b]
  rw [Subalgebra.mem_center_iff]
  exact generator_induction d (fun a => a * mon d i j r = mon d i j r * a)
    (by simp) (fun a b ha hb => by rw [add_mul,ha,hb,mul_add])
    (fun t a ha => by rw [smul_mul_assoc,ha,mul_smul_comm])
    (fun l a ha => by rw [mul_assoc,ha,← mul_assoc,comm,mul_assoc])

def selected {I : Type} (f : I → Index n) (hf : Function.Injective f)
    (e : ∀ p, Central d p ↔ p ∈ Set.range f) : Basis I k C := by
  let v : I → C := fun i => ⟨normal d (f i),normal_mem d ((e _).mpr ⟨i,rfl⟩)⟩
  let F := (C).val.toLinearMap
  refine Basis.mk (v := v) (LinearIndependent.of_comp F ?_) ?_
  · have eq : F ∘ v = basis d ∘ f := funext fun i => (basis_apply d _).symm
    rw [eq]
    exact (basis d).linearIndependent.comp f hf
  · intro z _
    let U := Submodule.span k (Set.range v)
    have mem : z.val ∈ U.map F := by
      rw [← (basis d).sum_repr z.val]
      apply Submodule.sum_mem
      rintro ⟨i,j,r⟩ _
      by_cases h : (basis d).repr z.val (i,j,r) = 0
      · simp [h]
      apply Submodule.smul_mem
      obtain ⟨a,ha⟩ := (e _).mp (support d z.property i j r h)
      rw [← ha,basis_apply]
      exact Submodule.mem_map.mpr ⟨v a,Submodule.subset_span ⟨a,rfl⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp mem
    exact (show w = z from Subtype.ext he) ▸ hw

abbrev TopIndex (n : ℕ) := {i : ZMod n // i ≠ -1} ⊕ ZMod n

def topIndex : TopIndex n → Index n
  | .inl i => (i.val,i.val,-i.val)
  | .inr r => (-1,-1,r)

/-- Lemma 7.7(a). The two families (7.5) form a basis. -/
def centerOne (h : M = 1) : Basis (TopIndex n) k C := by
  apply selected d topIndex
  · rintro (a|a) (b|b)
    · simp [topIndex,Subtype.ext_iff]
    · simp [topIndex,a.property]
    · simp [topIndex,Ne.symm b.property]
    · simp [topIndex]
  · rintro ⟨i,j,r⟩
    constructor
    · simp only [Central,h,one_mul,true_and]
      rintro ⟨rfl,hr⟩
      by_cases hi : i = -1
      · exact ⟨.inr r,by simp [topIndex,hi]⟩
      · exact ⟨.inl ⟨i,hi⟩,by simp [topIndex,hr.resolve_right hi]⟩
    · rintro ⟨a,ha⟩
      rw [← ha]
      cases a <;> simp [Central,topIndex,h]

theorem centerOne_apply (h : M = 1) (a : TopIndex n) :
    (centerOne d h a).val = normal d (topIndex a) := by
  simp only [centerOne,selected,Basis.mk_apply]

/-- Lemma 7.7(b), indexed by the exponent of x. -/
def centerOther (h : M ≠ 1) : Basis (ZMod n) k C := by
  apply selected d (fun i => (i,↑d.m⁻¹*i,-i))
  · exact fun _ _ e => congrArg Prod.fst e
  · rintro ⟨i,j,r⟩
    simp only [Central,h,false_and,or_false,Set.mem_range]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨M*j,by simp [← mul_assoc]⟩
    · rintro ⟨a,ha⟩
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj ha |>.imp_right Prod.mk.inj
      simp [← mul_assoc]

theorem centerOther_apply (h : M ≠ 1) (i : ZMod n) :
    (centerOther d h i).val = mon d i (↑d.m⁻¹*i) (-i) := by
  simp only [centerOther,selected,Basis.mk_apply,normal]

theorem finrank_centerOne (h : M = 1) : finrank k C = 2*n-1 := by
  rw [finrank_eq_card_basis (centerOne d h),Fintype.card_sum,
    Fintype.card_subtype_compl (fun i : ZMod n => i = -1),Fintype.card_subtype_eq,ZMod.card]
  have := NeZero.pos n
  omega

theorem finrank_centerOther (h : M ≠ 1) : finrank k C = n := by
  rw [finrank_eq_card_basis (centerOther d h),ZMod.card]

end CatLib.QuantumPlane
