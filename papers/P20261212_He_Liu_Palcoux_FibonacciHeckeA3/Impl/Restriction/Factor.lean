/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Factoring the exceptional three-by-three pivot Gram

The first pivot has squared length one. Off its unique point, the second
pivot has squared length three and the third pivot is everywhere positive,
with squared length eight on five points. This determines both supports.
-/

@[expose] public section
namespace CatLib.MoritaClassification.HeckeCenter.Exceptional
open Finset
open scoped Classical

def pivotR : Fin 7 → ℕ := ![0,0,0,0,0,0,1]
def pivotS : Fin 7 → ℕ := ![0,0,0,1,1,1,1]
def pivotT : Fin 7 → ℕ := ![0,1,1,1,1,2,3]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem pair {I : Finset ι} (s : ι → ℕ) (sz : ∀ i ∈ I, s i ≤ 1)
    (card : #I = 4) (sum : ∑ i ∈ I, s i = 2) :
    ∃ x y z w, x ∈ I ∧ y ∈ I ∧ z ∈ I ∧ w ∈ I ∧ s x = 0 ∧ s y = 0 ∧ s z = 1 ∧ s w = 1 ∧
      ∀ i ∈ I, i = x ∨ i = y ∨ i = z ∨ i = w := by
  have one : #{i ∈ I | s i = 1} = 2 := by
    rw [← sum]
    refine Eq.trans (b := ∑ i ∈ I, if s i = 1 then (1 : ℕ) else 0) (by simp) ?_
    refine sum_congr rfl fun i hi => ?_
    have := sz i hi
    split <;> omega
  have zero : #{i ∈ I | s i = 0} = 2 := by
    have q := card_filter_add_card_filter_not (s := I) (fun i => s i = 1)
    have eq : {i ∈ I | s i = 0} = {i ∈ I | ¬s i = 1} := by
      exact filter_congr fun i hi => by have := sz i hi; omega
    rw [eq]
    omega
  obtain ⟨x,y,_,h⟩ := card_eq_two.mp zero
  obtain ⟨z,w,_,k⟩ := card_eq_two.mp one
  have h' (i : ι) : i ∈ I ∧ s i = 0 ↔ i = x ∨ i = y := by
    rw [← mem_filter (p := fun i => s i = 0),h,mem_insert,mem_singleton]
  have k' (i : ι) : i ∈ I ∧ s i = 1 ↔ i = z ∨ i = w := by
    rw [← mem_filter (p := fun i => s i = 1),k,mem_insert,mem_singleton]
  have a := (h' x).mpr (.inl rfl)
  have b := (h' y).mpr (.inr rfl)
  have c := (k' z).mpr (.inl rfl)
  have d := (k' w).mpr (.inr rfl)
  refine ⟨x,y,z,w,a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2,fun i hi => ?_⟩
  have := sz i hi
  rw [← or_assoc, ← h', ← k']
  rcases (show s i = 0 ∨ s i = 1 by omega) with e|e
  · exact .inl ⟨hi,e⟩
  · exact .inr ⟨hi,e⟩

set_option maxHeartbeats 800000 in
theorem factor (o : ι) (card : Fintype.card ι = 7) (r s t : ι → ℕ)
    (zero : r o = 0 ∧ s o = 0 ∧ t o = 0)
    (dom : ∀ i, i ≠ o → r i = 0 → 0 < t i)
    (rr : ∑ i, r i * r i = 1)
    (rs : ∑ i, r i * s i = 1)
    (rt : ∑ i, r i * t i = 3)
    (ss : ∑ i, s i * s i = 4)
    (st : ∑ i, s i * t i = 7)
    (tt : ∑ i, t i * t i = 17) :
    ∃ e : Fin 7 ≃ ι, e 0 = o ∧ (∀ i, r (e i) = pivotR i) ∧
      (∀ i, s (e i) = pivotS i) ∧ (∀ i, t (e i) = pivotT i) := by
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, r i * r i ≠ 0 by omega)
  have rp : r p = 1 := by
    have le := single_le_sum (s := univ) (f := fun i => r i * r i)
      (fun i _ => Nat.zero_le _) (mem_univ p)
    by_contra h
    have : 2 ≤ r p := by
      by_cases z : r p = 0
      · rw [z, zero_mul] at hp; contradiction
      omega
    have := Nat.mul_le_mul this this
    omega
  have po : p ≠ o := fun he => by rw [he,zero.1] at rp; contradiction
  have re (i : ι) (hi : i ≠ p) : r i = 0 := by
    rw [← sum_erase_add _ _ (mem_univ p), rp] at rr
    have le := single_le_sum (s := univ.erase p) (f := fun i => r i * r i)
      (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨hi,mem_univ i⟩)
    have : r i * r i = 0 := by omega
    exact (mul_eq_zero.mp this).elim id id
  have sp : s p = 1 := by
    rw [sum_eq_single_of_mem p (mem_univ p) (fun i _ hi => by rw [re i hi,zero_mul]),rp,one_mul] at rs
    exact rs
  have tp : t p = 3 := by
    rw [sum_eq_single_of_mem p (mem_univ p) (fun i _ hi => by rw [re i hi,zero_mul]),rp,one_mul] at rt
    exact rt
  let I := (univ.erase p).erase o
  have mem (i : ι) : i ∈ I ↔ i ≠ o ∧ i ≠ p := by simp [I]
  have oi : o ∈ univ.erase p := mem_erase.mpr ⟨po.symm,mem_univ _⟩
  have size : #I = 5 := by
    unfold I
    rw [ card_erase_of_mem oi, card_erase_of_mem (mem_univ p), card_univ, card]
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ _ oi,
      sp, zero.2.1] at ss
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ _ oi,
      sp, tp, zero.2.1] at st
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ _ oi,
      tp, zero.2.2] at tt
  have one (i) (hi : i ∈ I) : s i ≤ 1 := by
    have le := single_le_sum (s := I) (f := fun i => s i * s i)
      (fun i _ => Nat.zero_le _) hi
    unfold I at le
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have pos (i) (hi : i ∈ I) : 1 ≤ t i :=
    dom _ ((mem i).mp hi).1 (re i ((mem i).mp hi).2)
  have ss' : ∑ i ∈ I, s i = 3 := by
    refine Eq.trans (b := ∑ i ∈ I, s i * s i) (sum_congr rfl fun i hi => ?_) ?_
    · have := one i hi
      rcases (show s i = 0 ∨ s i = 1 by omega) with e|e <;> rw [e]
    · unfold I; omega
  have tt' : ∑ i ∈ I, t i * t i = 8 := by unfold I; omega
  obtain ⟨q,hq,gt⟩ : ∃ i ∈ I, 1 < t i := by
    by_contra! h
    have z : ∑ i ∈ I, t i * t i ≤ ∑ _i ∈ I, 1 :=
      sum_le_sum fun i hi => Nat.mul_le_mul (h i hi) (h i hi)
    simp [size,tt'] at z
  let J := I.erase q
  have size' : #J = 4 := by unfold J; rw [card_erase_of_mem hq,size]
  have lower : 4 ≤ ∑ i ∈ J, t i * t i := by
    refine le_trans (b := ∑ _i ∈ J, 1) (by simp [size']) (sum_le_sum fun i hi => ?_)
    have := pos i (mem_of_mem_erase hi)
    exact Nat.mul_le_mul this this
  rw [← sum_erase_add _ _ hq] at tt'
  have tq : t q = 2 := by
    unfold J at lower
    by_contra h
    have z : 3 ≤ t q := by omega
    have := Nat.mul_le_mul z z
    omega
  have tj (i) (hi : i ∈ J) : t i = 1 := by
    have bound : 3 ≤ ∑ j ∈ J.erase i, t j * t j := by
      refine le_trans (b := ∑ _j ∈ J.erase i, 1)
        (by simp [card_erase_of_mem hi,size']) (sum_le_sum fun j hj => ?_)
      have := pos j (mem_of_mem_erase (mem_of_mem_erase hj))
      exact Nat.mul_le_mul this this
    change (∑ j ∈ J, t j * t j) + _ = 8 at tt'
    rw [← sum_erase_add _ _ hi,tq] at tt'
    have := pos i (mem_of_mem_erase hi)
    by_contra h
    have g : 2 ≤ t i := by omega
    have := Nat.mul_le_mul g g
    omega
  have sq : s q = 1 ∧ ∑ i ∈ J, s i = 2 := by
    change (∑ i ∈ I, s i * t i) + _ + _ = 7 at st
    rw [← sum_erase_add _ _ hq,tq, sum_congr (s₂ := J) (g := s) rfl
      (fun i hi => by rw [tj i hi,mul_one])] at st
    rw [← sum_erase_add _ _ hq] at ss'
    change (∑ i ∈ J, s i) + s q = 3 at ss'
    simp only [zero_mul, one_mul, add_zero] at st
    change (∑ i ∈ J, s i) + s q * 2 + 3 = 7 at st
    constructor <;> omega
  obtain ⟨x,y,z,w,hx,hy,hz,hw,sx,sy,sz,sw,cover⟩ :=
    pair s (fun i hi => one i (mem_of_mem_erase hi)) size' sq.2
  let f : Fin 7 → ι := ![o,x,y,z,w,q,p]
  have surj : Function.Surjective f := by
    intro i
    by_cases ho : i = o
    · exact ⟨0,ho.symm⟩
    by_cases hi : i = p
    · exact ⟨6,hi.symm⟩
    by_cases hj : i = q
    · exact ⟨5,hj.symm⟩
    rcases cover i (mem_erase.mpr ⟨hj,(mem _).mpr ⟨ho,hi⟩⟩) with h|h|h|h
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,by simp [card]⟩
  have rj (i) (hi : i ∈ J) := re i ((mem i).mp (mem_of_mem_erase hi)).2
  refine ⟨Equiv.ofBijective f bij,rfl,?_,?_,?_⟩
  · exact fun i => by
      change r (f i) = _
      fin_cases i <;> first | exact zero.1 | exact rp | exact rj _ hx | exact rj _ hy | exact rj _ hz | exact rj _ hw | exact re q ((mem q).mp hq).2
  · exact fun i => by
      change s (f i) = _
      fin_cases i <;> first | exact zero.2.1 | exact sx | exact sy | exact sz | exact sw | exact sq.1 | exact sp
  · exact fun i => by
      change t (f i) = _
      fin_cases i <;> first | exact zero.2.2 | exact tj _ hx | exact tj _ hy | exact tj _ hz | exact tj _ hw | exact tq | exact tp

end CatLib.MoritaClassification.HeckeCenter.Exceptional
