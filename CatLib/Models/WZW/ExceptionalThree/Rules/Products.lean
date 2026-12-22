/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:20:37 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Rules.Cycle

/-! # Products of odd simples in the Izumi–Xu extension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree.Rules
open CategoryTheory MonoidalCategory Limits FusionCenter GrothendieckRing Finset
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]

abbrev n (i j l : SimpleClass V) := fusionMultiplicity ℂ i.rep j.rep l.rep

private theorem force (a b : ℕ) (e : (a:ℝ) + b * δ = δ) : a = 0 ∧ b = 1 := by
  have lo := large
  have hi := bounds.2.2.2.2
  have h : b ≠ 0 := by
    intro z
    rw [z,Nat.cast_zero,zero_mul,add_zero] at e
    have : 3 < a := by exact_mod_cast lo.trans_eq e.symm
    have : a < 4 := by exact_mod_cast e.trans_lt hi
    omega
  have hb : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero h
  have he : (b:ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) a]
  rw [he,one_mul] at e
  exact ⟨by exact_mod_cast (show (a:ℝ) = 0 by linarith),by exact_mod_cast he⟩

variable [Fintype (SimpleClass V)]
namespace Cycle
variable {F : Frame V} (C : Cycle F)

include C in
theorem even_product (i j : SimpleClass V) (a : F.γ.degree i ≠ 1) (b : F.γ.degree j ≠ 1) :
    q i * q j = n i j (u V) • (1 : GrothendieckRing V) + n i j C.g • q C.g +
      n i j C.h • q C.h + n i j F.x • q F.x ∧
    (n i j (u V) : ℝ) + n i j C.g + n i j C.h + n i j F.x * δ = d i * d j := by
  let T := univ.filter (fun l => F.γ.degree l = 1)
  have tx : F.x ∈ T := by simp [T,F.even]
  have e : q i * q j = ∑ l ∈ T, n i j l • q l := by
    rw [← show of (i.rep ⊗ j.rep) = q i * q j from of_tensor _ _,of_eq_sum_simples ℂ]
    simp only [natCast_zsmul]
    refine (sum_subset (subset_univ T) ?_).symm
    intro l _ hl
    change n i j l • q l = 0
    suffices z : n i j l = 0 by rw [z,zero_smul]
    by_contra z
    have t : ∀ c d : Parity, c ≠ 1 → d ≠ 1 → c * d = 1 := by decide
    apply hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← t _ _ a b]
    apply F.γ.mul_degree
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ i * fusionClassBasis ℂ j) l ≠ 0
    rwa [fusionClassBasis_mul_coeff,Nat.cast_ne_zero]
  rw [← add_sum_erase _ _ tx,show T.erase F.x = F.E from rfl,C.eq,
    sum_insert (by simp [Ne.symm C.gu,Ne.symm C.hu]),sum_insert (by simp [C.gh]),
    sum_singleton,qu] at e
  constructor
  · rw [e]; abel
  · have w := congrArg (fusionFPCharacter ℂ) e
    simp only [map_mul,map_add,map_natCast,nsmul_eq_mul,mul_one,q,fusionFPCharacter_of] at w
    rw [show fusionFPDim ℂ C.g.rep = 1 from C.dg, show fusionFPDim ℂ C.h.rep = 1 from C.dh,
        show fusionFPDim ℂ F.x.rep = δ from F.dx,mul_one,mul_one] at w
    unfold d
    linarith

theorem mm : q F.m * q F.m = 1 + q C.g + q C.h := by
  have o := (F.odd F.m).mpr (.inl rfl)
  obtain ⟨p,t⟩ := C.even_product _ _ o o
  rw [F.dm,← sq,Real.sq_sqrt (by norm_num)] at t
  have le (l) (h : d l = 1) : n F.m F.m l ≤ 1 := by
    have w := realFusionMatrix_bound ℂ F.m F.m l
    change (n F.m F.m l : ℝ) * d F.m ≤ d F.m * d l at w
    rw [h,mul_one] at w
    have e := (mul_le_mul_iff_left₀ (fusionFPDim_rep_pos ℂ F.m)).mp
      (w.trans_eq (one_mul _).symm)
    exact_mod_cast e
  have z : n F.m F.m F.x = 0 := by
    by_contra nz
    have h : (1:ℝ) ≤ n F.m F.m F.x := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero nz)
    have s : 0 ≤ (n F.m F.m (u V) : ℝ) + n F.m F.m C.g + n F.m F.m C.h := by positivity
    nlinarith [large]
  rw [z,Nat.cast_zero,zero_mul,add_zero] at t
  have a := le _ du
  have b := le _ C.dg
  have c := le _ C.dh
  norm_cast at t
  rw [p,z,show n F.m F.m (u V) = 1 by omega,show n F.m F.m C.g = 1 by omega,
    show n F.m F.m C.h = 1 by omega]
  simp

include C in
theorem exceptional (i j : SimpleClass V) (a : F.γ.degree i ≠ 1) (b : F.γ.degree j ≠ 1)
    (e : d i * d j = δ) : q i * q j = q F.x := by
  obtain ⟨p,t⟩ := C.even_product _ _ a b
  obtain ⟨z,h⟩ := force (n i j (u V) + n i j C.g + n i j C.h) (n i j F.x)
    (by push_cast; exact t.trans e)
  rw [p,h,show n i j (u V) = 0 by omega,show n i j C.g = 0 by omega,
    show n i j C.h = 0 by omega]
  simp

include C in
theorem pair (v) (hv : v ∈ F.s) (sv : fusionDualClass ℂ v = v) :
    q F.m * q v = q F.x ∧ q v * q F.m = q F.x ∧ q v * q v = 1 + q F.x := by
  have a := (F.odd F.m).mpr (.inl rfl)
  have b := (F.odd v).mpr (.inr hv)
  have h := (F.column v hv).2
  refine ⟨C.exceptional _ _ a b (by rw [F.dm,h,mul_comm,rm]),
    C.exceptional _ _ b a (by rw [F.dm,h,rm]),?_⟩
  obtain ⟨p,t⟩ := C.even_product _ _ b b
  have l := fusionMultiplicity_unit ℂ v v
  rw [sv,ite_eq_left rfl] at l
  have w : n v v (u V) = 1 := by exact_mod_cast l
  rw [w,Nat.cast_one,h,rr] at t
  obtain ⟨z,k⟩ := force (n v v C.g + n v v C.h) (n v v F.x) (by push_cast; linarith)
  rw [p,w,k,show n v v C.g = 0 by omega,show n v v C.h = 0 by omega]
  simp

end Cycle

end CatLib.WZW.ExceptionalThree.Rules
