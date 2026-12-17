/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PivotGrams
public import Mathlib.Tactic

/-! # Exhaustive four-pivot Gram factorizations

Choose a column of largest key. The first two coordinates are disjoint
zero-one indicators. In the regular case every column with both zero
occurs in a dual pair. The remaining two rows satisfy Cauchy–Schwarz.
These tests leave nineteen profiles in §3 and two in §4 before the
indicator-zero test for the latter.
-/

@[expose] public section
namespace CatLib.MoritaClassification.FourPivot

structure Column where
  r : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
deriving DecidableEq, Repr

def Column.sign (v : Column) : FourPivot → ℤ
  | .eight => (v.t : ℤ) - 2*v.r - v.s
  | .regular => v.r + v.s

def Column.dim (v : Column) : FourPivot → ℕ × ℕ
  | .eight => (4*v.r+v.s+v.u, v.r+v.t+2*v.u)
  | .regular => (v.r+v.t+v.u-v.s, v.r+2*v.t+v.u)

def Column.rank (v : Column) : ℕ := v.t^2 + v.u^2
def Column.key (v : Column) : ℕ := 2000*v.r + 1000*v.s + 10*v.rank + v.t

def Column.count (v : Column) (d : FourPivot) : ℕ :=
  if d == .regular && v.r + v.s == 0 then 2 else 1

def Column.Ok (v : Column) (d : FourPivot) : Prop :=
  v.r + v.s ≤ 1 ∧ v.t ≤ 5 ∧ v.u ≤ 5 ∧ 0 < v.r+v.t+v.u ∧
  -1 ≤ v.sign d ∧ v.sign d ≤ 1

structure Budget where
  r : ℕ
  s : ℕ
  rt : ℕ
  ru : ℕ
  st : ℕ
  su : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Budget.start : FourPivot → Budget
  | .eight => ⟨1,4,3,4,6,3,21,18,25⟩
  | .regular => ⟨3,6,4,1,1,10,27,14,31⟩

def Budget.first (B : Budget) : ℕ := if B.r > 0 then 1 else 0
def Budget.second (B : Budget) : ℕ := if B.r = 0 ∧ B.s > 0 then 1 else 0

def bound (d : FourPivot) (r s rt st x : ℕ) :=
  if r = 1 then min rt 5 else if s = 1 then min st 5 else
  Nat.sqrt (if d = .regular then x/2 else x)

private theorem fits {d : FourPivot} {v : Column} {t rt st x : ℕ}
    (ok : v.Ok d) (small : t ≤ 5)
    (hr : v.r*t ≤ rt) (hs : v.s*t ≤ st) (hx : v.count d * t^2 ≤ x) :
    t ≤ bound d v.r v.s rt st x := by
  unfold bound
  split
  · rename_i h
    rw [h,one_mul] at hr
    exact le_min hr small
  split
  · rename_i h
    rw [h,one_mul] at hs
    exact le_min hs small
  have z : v.r+v.s = 0 := by have := ok.1; omega
  rw [Nat.le_sqrt,← pow_two]
  cases d <;> simp [Column.count,z] at hx ⊢ <;> omega

def options (d : FourPivot) (B : Budget) : List Column :=
  let r := B.first
  let s := B.second
  let m := bound d r s B.rt B.st B.x
  let n := bound d r s B.ru B.su B.z
  (((List.range (m+1)).flatMap fun t => (List.range (n+1)).map fun u => Column.mk r s t u)).filter
    fun v => 0 < v.r+v.t+v.u && -1 ≤ v.sign d && v.sign d ≤ 1

def scan (d : FourPivot) : ℕ → ℕ → Budget → ℕ → List (List Column)
  | 0, _, _, _ => []
  | fuel+1, n, B, prev =>
    if n == 0 then
      if B.r+B.s+B.rt+B.ru+B.st+B.su+B.x+B.y+B.z == 0 then [[]] else []
    else if B.y^2 > B.x*B.z then [] else
    (options d B).flatMap fun v =>
      let w := v.count d
      if v.key ≤ prev && (v.r+v.s > 0 || B.x+B.z ≤ n*v.rank) &&
          v.r*v.t ≤ B.rt && v.r*v.u ≤ B.ru && v.s*v.t ≤ B.st && v.s*v.u ≤ B.su &&
          (v.r = 0 || B.r ≠ 1 || (v.t = B.rt && v.u = B.ru)) &&
          (v.s = 0 || B.s ≠ 1 || (v.t = B.st && v.u = B.su)) &&
          w * v.t^2 ≤ B.x && w*v.t*v.u ≤ B.y && w * v.u^2 ≤ B.z then
        let next := Budget.mk (B.r-v.r) (B.s-v.s)
          (B.rt-v.r*v.t) (B.ru-v.r*v.u) (B.st-v.s*v.t) (B.su-v.s*v.u)
          (B.x-w*v.t^2) (B.y-w*v.t*v.u) (B.z-w*v.u^2)
        (scan d fuel (n-w) next v.key).map (fun L => List.replicate w v ++ L)
      else []

def count : FourPivot → ℕ
  | .eight => 7
  | .regular => 23

def profiles (d : FourPivot) := scan d 25 d.count (Budget.start d) 3000

open Finset
variable {ι : Type*} (d : FourPivot) (p : ι → Column)

def budget (I : Finset ι) : Budget :=
  ⟨∑ i ∈ I, (p i).r, ∑ i ∈ I, (p i).s,
   ∑ i ∈ I, (p i).r*(p i).t, ∑ i ∈ I, (p i).r*(p i).u,
   ∑ i ∈ I, (p i).s*(p i).t, ∑ i ∈ I, (p i).s*(p i).u,
   ∑ i ∈ I, (p i).t^2, ∑ i ∈ I, (p i).t*(p i).u, ∑ i ∈ I, (p i).u^2⟩

theorem Column.rank_le {v : Column} (h : v.Ok d) : v.rank ≤ 50 := by
  unfold Column.rank
  nlinarith [h.2.1,h.2.2.1]

theorem Column.count_mul {v : Column} :
    v.count d * v.r = v.r ∧ v.count d * v.s = v.s := by
  unfold Column.count
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    omega
  simp

private theorem choose_kind {I : Finset ι} (ok : ∀ i ∈ I, (p i).Ok d) (m : ι) (mem : m ∈ I)
    (max : ∀ i ∈ I, (p i).key ≤ (p m).key) :
    (p m).r = (budget p I).first ∧ (p m).s = (budget p I).second ∧
      (0 < (p m).r+(p m).s ∨ (budget p I).x + (budget p I).z ≤ I.card * (p m).rank) := by
  have upper (i : ι) (h : i ∈ I) :
      (p i).r ≤ (p m).r ∧ ((p m).r = 0 → (p i).s ≤ (p m).s) ∧
        ((p m).r+(p m).s = 0 → (p i).rank ≤ (p m).rank) := by
    have hv := (ok i h).1
    have hc := (ok m mem).1
    have small := (ok m mem).2.1
    have bound := Column.rank_le d (ok m mem)
    have eq := max i h
    unfold Column.key at eq
    omega
  have hr : (budget p I).r = 0 ↔ (p m).r = 0 := by
    constructor
    · intro h
      exact Nat.eq_zero_of_le_zero (h ▸ (show (p m).r ≤ (budget p I).r from
        single_le_sum (f := fun i => (p i).r) (fun _ _ => Nat.zero_le _) mem))
    intro h
    exact sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero ((upper i hi).1.trans_eq h)
  have hs (z : (p m).r = 0) : (budget p I).s = 0 ↔ (p m).s = 0 := by
    constructor
    · intro h
      exact Nat.eq_zero_of_le_zero (h ▸ (show (p m).s ≤ (budget p I).s from
        single_le_sum (f := fun i => (p i).s) (fun _ _ => Nat.zero_le _) mem))
    intro h
    exact sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (((upper i hi).2.1 z).trans_eq h)
  have v := (ok m mem).1
  refine ⟨by unfold Budget.first; split <;> omega, ?_, ?_⟩
  · by_cases z : (p m).r = 0
    · have := hs z
      unfold Budget.second
      split <;> omega
    unfold Budget.second
    split <;> omega
  by_cases z : (p m).r+(p m).s = 0
  · right
    simp only [budget, ← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (upper i hi).2.2 z
  exact .inl (by omega)

/-- A dual involution forces duplicate columns in the zero-indicator sector.
For the rank-eight candidate only the post-enumeration pairing is needed. -/
def Paired (I : Finset ι) (δ : ι → ι) : Prop :=
  ∀ i ∈ I, (p i).count d = 2 → δ i ∈ I ∧ δ i ≠ i ∧ p (δ i) = p i

private theorem peel {I : Finset ι} {δ : ι → ι} (inv : Function.Involutive δ)
    (pair : Paired d p I δ) (m : ι) (mem : m ∈ I) :
    ∃ J : Finset ι, J ⊆ I ∧ Paired d p J δ ∧ J.card + (p m).count d = I.card ∧
      ∀ f : Column → ℕ, (∑ i ∈ J, f (p i)) + (p m).count d * f (p m) = ∑ i ∈ I, f (p i) := by
  classical
  have one : (p m).count d = 1 ∨ (p m).count d = 2 := by unfold Column.count; split <;> simp
  rcases one with c|c
  · refine ⟨I.erase m, erase_subset _ _, ?_, by rw [c, card_erase_add_one mem], fun f => ?_⟩
    · intro i hi hv
      obtain ⟨j,k,g⟩ := pair _ (mem_of_mem_erase hi) hv
      have ne : δ i ≠ m := by rintro rfl; rw [g,hv] at c; contradiction
      exact ⟨mem_erase.mpr ⟨ne,j⟩,k,g⟩
    rw [c,one_mul]
    exact sum_erase_add _ _ mem
  obtain ⟨j,k,g⟩ := pair m mem c
  have hj := mem_erase.mpr ⟨k,j⟩
  refine ⟨(I.erase m).erase (δ m), (erase_subset _ _).trans (erase_subset _ _), ?_,
    by rw [c]; have := card_erase_add_one hj; have := card_erase_add_one mem; omega, fun f => ?_⟩
  · intro i hi hv
    simp only [mem_erase] at hi
    obtain ⟨q,r,s⟩ := pair i hi.2.2 hv
    refine ⟨?_,r,s⟩
    simp only [mem_erase]
    exact ⟨fun eq => hi.2.1 (inv.injective eq), fun eq => hi.1 ((inv i).symm.trans
      (congrArg δ eq)), q⟩
  rw [c, two_mul, ← add_assoc]
  have h := sum_erase_add (I.erase m) (fun i => f (p i)) hj
  rw [g] at h
  rw [h, sum_erase_add _ _ mem]

private theorem empty_product {I : Finset ι} (f g : ι → ℕ)
    (hz : ∑ i ∈ I, f i = 0) : ∑ i ∈ I, f i * g i = 0 :=
  sum_eq_zero fun i hi => by
    have z : f i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi).trans_eq hz)
    rw [z,zero_mul]

set_option maxHeartbeats 1800000 in
private theorem covers {δ : ι → ι} (inv : Function.Involutive δ)
    (fuel : ℕ) (I : Finset ι) (n : ℕ) (B : Budget) (prev : ℕ)
    (ok : ∀ i ∈ I, (p i).Ok d) (pair : Paired d p I δ)
    (card : I.card = n) (len : n < fuel) (eq : budget p I = B)
    (bound : ∀ i ∈ I, (p i).key ≤ prev) :
    ∃ L ∈ scan d fuel n B prev,
      ∀ f : Column → ℕ, (L.map f).sum = ∑ i ∈ I, f (p i) := by
  classical
  induction fuel generalizing n prev B I with
  | zero => omega
  | succ fuel ih =>
    by_cases z : n = 0
    · rw [z] at card ⊢
      have := card_eq_zero.mp card
      subst I B
      exact ⟨[],by simp [scan,budget],by simp⟩
    have gram : B.y^2 ≤ B.x*B.z := by
      rw [← eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq I (fun i => (p i).t) (fun i => (p i).u)
    obtain ⟨m,hm,large⟩ := I.exists_max_image (fun i => (p i).key) (card_pos.mp (by omega))
    let v := p m
    let w := v.count d
    have hv := ok m hm
    obtain ⟨rv,sv,rank⟩ := choose_kind d p ok m hm large
    rw [eq] at rv sv
    rw [eq,card] at rank
    obtain ⟨J,sub,pj,sj,take⟩ := peel d p inv pair m hm
    let E := budget p J
    have tr : E.r + v.r = B.r := by
      rw [← eq]
      have h := take Column.r
      rw [(Column.count_mul d).1] at h
      exact h
    have ts : E.s + v.s = B.s := by
      rw [← eq]
      have h := take Column.s
      rw [(Column.count_mul d).2] at h
      exact h
    have takeR (f : Column → ℕ) :
        (∑ i ∈ J, (p i).r * f (p i)) + v.r*f v = ∑ i ∈ I, (p i).r * f (p i) := by
      have h := take fun q => q.r * f q
      rw [← mul_assoc, (Column.count_mul d).1] at h
      exact h
    have takeS (f : Column → ℕ) :
        (∑ i ∈ J, (p i).s * f (p i)) + v.s*f v = ∑ i ∈ I, (p i).s * f (p i) := by
      have h := take fun q => q.s * f q
      rw [← mul_assoc, (Column.count_mul d).2] at h
      exact h
    have trt : E.rt + v.r*v.t = B.rt := by rw [← eq]; exact takeR Column.t
    have tru : E.ru + v.r*v.u = B.ru := by rw [← eq]; exact takeR Column.u
    have tst : E.st + v.s*v.t = B.st := by rw [← eq]; exact takeS Column.t
    have tsu : E.su + v.s*v.u = B.su := by rw [← eq]; exact takeS Column.u
    have tx : E.x + w * v.t^2 = B.x := by rw [← eq]; exact take fun q => q.t^2
    have ty : E.y + w*v.t*v.u = B.y := by rw [← eq,mul_assoc]; exact take fun q => q.t*q.u
    have tz : E.z + w * v.u^2 = B.z := by rw [← eq]; exact take fun q => q.u^2
    have opt : v ∈ options d B := by
      unfold options
      simp only [← rv, ← sv,List.mem_filter, Bool.and_eq_true,decide_eq_true_eq]
      have lt := fits hv hv.2.1 (show v.r*v.t ≤ B.rt by omega)
        (show v.s*v.t ≤ B.st by omega) (show w*v.t^2 ≤ B.x by omega)
      have lu := fits hv hv.2.2.1 (show v.r*v.u ≤ B.ru by omega)
        (show v.s*v.u ≤ B.su by omega) (show w*v.u^2 ≤ B.z by omega)
      exact ⟨List.mem_flatMap.mpr ⟨v.t,List.mem_range.mpr (Nat.lt_succ_of_le lt),
        List.mem_map.mpr ⟨v.u,List.mem_range.mpr (Nat.lt_succ_of_le lu),rfl⟩⟩,
        ⟨hv.2.2.2.1,hv.2.2.2.2.1⟩,hv.2.2.2.2.2⟩
    have lastR : (v.r = 0 ∨ B.r ≠ 1) ∨ v.t = B.rt ∧ v.u = B.ru := by
      by_cases h : v.r = 0 ∨ B.r ≠ 1
      · exact .inl h
      have zr : E.r = 0 := by omega
      have zt : E.rt = 0 := empty_product (I := J) (fun i => (p i).r) (fun i => (p i).t) zr
      have zu : E.ru = 0 := empty_product (I := J) (fun i => (p i).r) (fun i => (p i).u) zr
      rw [zt,show v.r = 1 by omega,one_mul,zero_add] at trt
      rw [zu,show v.r = 1 by omega,one_mul,zero_add] at tru
      exact .inr ⟨trt,tru⟩
    have lastS : (v.s = 0 ∨ B.s ≠ 1) ∨ v.t = B.st ∧ v.u = B.su := by
      by_cases h : v.s = 0 ∨ B.s ≠ 1
      · exact .inl h
      have zs : E.s = 0 := by omega
      have zt : E.st = 0 := empty_product (I := J) (fun i => (p i).s) (fun i => (p i).t) zs
      have zu : E.su = 0 := empty_product (I := J) (fun i => (p i).s) (fun i => (p i).u) zs
      rw [zt,show v.s = 1 by omega,one_mul,zero_add] at tst
      rw [zu,show v.s = 1 by omega,one_mul,zero_add] at tsu
      exact .inr ⟨tst,tsu⟩
    have sw : J.card + w = n := sj.trans card
    have len' : n-w < fuel := by
      have : 0 < w := by unfold w Column.count; split <;> decide
      omega
    obtain ⟨L,mem,sum⟩ := ih J (n-w) E v.key (fun i hi => ok i (sub hi)) pj (by omega) len'
      rfl (fun i hi => large i (sub hi))
    refine ⟨List.replicate w v ++ L,?_,fun f => ?_⟩
    · rw [scan,ite_eq_right (by simpa using z),ite_eq_right (not_lt.mpr gram)]
      refine List.mem_flatMap.mpr ⟨v,opt,?_⟩
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,← show w = v.count d from rfl]
      have lim : v.key ≤ prev := bound _ hm
      rw [ite_eq_left (by exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lim,rank⟩,by omega⟩,by omega⟩,by omega⟩,
        by omega⟩,lastR⟩,lastS⟩,by omega⟩,by omega⟩,by omega⟩)]
      apply List.mem_map.mpr
      refine ⟨L,?_,rfl⟩
      rw [← tr,← ts,← trt,← tru,← tst,← tsu,← tx,← ty,← tz]
      simpa only [Nat.add_sub_cancel] using mem
    simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      smul_eq_mul,sum]
    rw [add_comm]
    exact take f

theorem in_profiles {δ : ι → ι} (inv : Function.Involutive δ)
    (I : Finset ι) (ok : ∀ i ∈ I, (p i).Ok d) (pair : Paired d p I δ)
    (card : I.card = d.count) (eq : budget p I = Budget.start d) :
    ∃ L ∈ profiles d, ∀ f : Column → ℕ, (L.map f).sum = ∑ i ∈ I, f (p i) := by
  refine covers d p inv _ I _ _ _ ok pair card (by cases d <;> decide) eq ?_
  intro i hi
  have := (ok i hi).1
  have := (ok i hi).2.1
  have := Column.rank_le d (ok i hi)
  unfold Column.key
  omega

end CatLib.MoritaClassification.FourPivot
