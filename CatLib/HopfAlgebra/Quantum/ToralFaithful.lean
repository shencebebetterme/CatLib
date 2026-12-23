/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:45:23 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.QuantumGroup

/-! # Toral separation in finite Drinfeld–Jimbo quotients -/

public section
namespace CatLib.QuantumGroup
open Coalgebra Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ℕ}

theorem dvd_coords {A : Matrix ι ι ℤ} (hd : l.Coprime A.det.natAbs)
    (v : ι → ℤ) (h : ∀ i, (l : ℤ) ∣ (A *ᵥ v) i) (i : ι) : (l : ℤ) ∣ v i := by
  have e : IsCoprime (l : ℤ) A.det := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
  apply e.dvd_of_dvd_mul_left
  have a : (l : ℤ) ∣ (A.adjugate *ᵥ (A *ᵥ v)) i :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _
  rwa [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at a

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {D : Datum k ι} (π : U D →ₐc[k] H) (surj : Function.Surjective π)
    (hq : IsPrimitiveRoot D.q l) (hd : ∀ i, (D.d i).Coprime l)
    (det : l.Coprime D.A.det.natAbs)

include hq hd det in
theorem toral_separation (v : ι → ℤ)
    (h : ∀ i, ((D.param i ^ ((D.A *ᵥ v) i) : kˣ) : k) = 1) (i : ι) : (l : ℤ) ∣ v i := by
  apply dvd_coords det v _ i
  intro j
  have a : IsPrimitiveRoot (D.param j) l := hq.pow_of_coprime _ (hd j)
  rw [a.eq_orderOf,orderOf_dvd_iff_zpow_eq_one]
  exact Units.ext (h j)

omit [Fintype ι] [DecidableEq ι] in
theorem toral_abelian (hs : Function.Surjective π) (x y : GroupLike k H) : x*y = y*x := by
  suffices Commute x y from this
  induction toral_generators π hs x using Submonoid.closure_induction with
  | one => exact .one_left _
  | mul _ _ _ _ a b => exact a.mul_left b
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    induction toral_generators π hs y using Submonoid.closure_induction with
    | one => exact .one_right _
    | mul _ _ _ _ a b => exact a.mul_right b
    | mem _ h => obtain ⟨j,rfl⟩ := h; exact toral_commute π i j

include surj in
theorem toral_word (g : GroupLike k H) :
    letI : CommGroup (GroupLike k H) := ⟨toral_abelian π surj⟩
    ∃ v : ι → ℤ, g = ∏ i, toral π i ^ v i ∧
      ∀ j, g.val * π (E D j) = ((D.param j ^ ((D.A *ᵥ v) j) : kˣ) : k) • (π (E D j) * g.val) := by
  let : CommGroup (GroupLike k H) := ⟨toral_abelian π surj⟩
  induction toral_generators π surj g using Submonoid.closure_induction with
  | one => exact ⟨0,by simp,by simp⟩
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨Pi.single i 1,?_,fun j => ?_⟩
    · rw [Finset.prod_eq_single i]
      · simp
      · intro j _ h; simp [Pi.single_eq_of_ne h]
      · simp
    · rw [mulVec_single_one]
      change π (K D i) * π (E D j) = D.w j i • (π (E D j) * π (K D i))
      rw [← map_mul,K_mul_E,map_smul,map_mul,D.w_symm]
  | mul x y _ _ a b =>
    obtain ⟨v,hv,ev⟩ := a
    obtain ⟨w,hw,ew⟩ := b
    refine ⟨v+w,?_,fun j => ?_⟩
    · simp only [Pi.add_apply,_root_.zpow_add,Finset.prod_mul_distrib,← hv,← hw]
    · rw [GroupLike.val_mul,mul_assoc,ew,mul_smul_comm,← mul_assoc,ev,smul_mul_assoc,
        mul_assoc,smul_smul,mulVec_add,Pi.add_apply,_root_.zpow_add,Units.val_mul,mul_comm ((D.param j ^ ((D.A *ᵥ w) j) : kˣ) : k)]

variable (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (odd : Odd l) (hl : 1 < l)

include fin hq hd odd hl in
theorem weight_ne_one {i j : ι} (hij : D.A i j ≠ 0) : D.w i j ≠ 1 := by
  rintro h
  by_cases e : i = j
  · subst j
    exact (diagonal_primitive D hq odd i (hd i)).ne_one hl h
  have neg (a b : ι) (hne : a ≠ b) (hn : D.A a b ≠ 0) (he : D.w a b = 1) :
      D.A a b ≤ -2 := by
    have pr : IsPrimitiveRoot (D.param a) l := hq.pow_of_coprime _ (hd a)
    have dvd : (l : ℤ) ∣ D.A a b := by
      rw [pr.eq_orderOf,orderOf_dvd_iff_zpow_eq_one]
      exact Units.ext he
    have := Int.natAbs_le_of_dvd_ne_zero dvd hn
    have := D.offDiag_nonpos a b hne
    omega
  have a := neg i j e hij h
  have b := neg j i (Ne.symm e) (mt (fin.zero_comm j i).mp hij) ((D.w_symm _ _).trans h)
  obtain ⟨d,hd',pd⟩ := fin.exists_posDef
  have ne : (Pi.single i 1 + Pi.single j 1 : ι → ℤ) ≠ 0 := by
    intro eq
    simpa [Pi.single_apply,e] using congrFun eq i
  have t := pd.dotProduct_mulVec_pos ne
  rw [star_trivial,add_dotProduct,single_dotProduct,single_dotProduct,mulVec_add,
    mulVec_single_one,mulVec_single_one] at t
  simp only [one_mul,Pi.add_apply,col_apply,diagonal_mul,D.diag] at t
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (hd' i).le (show 2 + D.A i j ≤ 0 by omega),
    mul_nonpos_of_nonneg_of_nonpos (hd' j).le (show D.A j i + 2 ≤ 0 by omega)]

omit [FiniteDimensional k H] in
include fin conn hq hd odd hl in
theorem roots_survive (powK : ∀ i, π (K D i)^l = 1)
    (nontriv : π.toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k (U D))) (i : ι) :
    π (E D i) ≠ 0 ∧ π (F D i) ≠ 0 := by
  classical
  let b (j : ι) : ℕ := if π (K D j) = 1 then 1 else 0
  have h : D.A.BlockTriangular b := by
    intro a c lt
    have ha : π (K D a) = 1 := by
      by_contra ne
      simp [b,ne] at lt
    by_contra ne
    have hc := (vanish_of_toral π a c ha (weight_ne_one hq hd fin odd hl ne)).1
    have eq := toral_of_zero_commutator π c (.inl hc) (powK c) odd
    simp [b,eq,ha] at lt
  obtain ⟨v,hv⟩ := D.A.isIndecomposable_iff_blockTriangular_const.mp conn b h
  by_contra! he
  have ht := toral_of_zero_commutator π i (or_iff_not_imp_left.mpr he) (powK i) odd
  apply nontriv
  apply trivial_of_toral π _ (fun j => (diagonal_primitive D hq odd j (hd j)).ne_one hl)
  intro j
  have eq : b j = b i := by rw [hv]; rfl
  by_contra ne
  simp [b,ne,ht] at eq

variable {B : Type*} [Ring B] [HopfAlgebra k B] (f : H →ₐc[k] B)

include surj hq hd det in
theorem toral_faithful (powK : ∀ i, π (K D i)^l = 1)
    (survive : ∀ j, f (π (E D j)) ≠ 0) :
    Function.Injective fun g : GroupLike k H => f g.val := by
  let : CommGroup (GroupLike k H) := ⟨toral_abelian π surj⟩
  have ker (g : GroupLike k H) (hg : f g.val = 1) : g = 1 := by
    obtain ⟨v,hv,ev⟩ := toral_word π surj g
    have a : ∀ i, (l : ℤ) ∣ v i := by
      apply toral_separation hq hd det
      intro i
      have t := congrArg f (ev i)
      rw [map_mul,map_smul,map_mul,hg,one_mul,mul_one] at t
      exact smul_left_injective k (survive i) (t.symm.trans (one_smul k _).symm)
    rw [hv]
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨m,hm⟩ := a i
    have e : toral π i ^ l = 1 :=
      GroupLike.val_injective ((GroupLike.val_pow _ _).trans (powK i))
    rw [hm,_root_.zpow_mul,zpow_natCast,e,_root_.one_zpow]
  intro x y h
  change f x.val = f y.val at h
  apply mul_inv_eq_one.mp
  apply ker
  rw [GroupLike.val_mul,map_mul,h,← map_mul,← GroupLike.val_mul,mul_inv_cancel,
    GroupLike.val_one,map_one]

end CatLib.QuantumGroup
