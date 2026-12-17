/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:16:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedWindows

/-! # Short traces for products of rank-one maps

In a shortest product with nonintegral trace, cutting after each letter
gives independent vectors. Skipping a block gives a shorter trace and
duplicating a block multiplies the original trace by a shorter one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

def RankOneOrZero (T : M) : Prop := ∃ (u : V) (φ : Dual ℂ V), T = φ.smulRight u

theorem product_form (u : V) (φ : Dual ℂ V) (B : M) :
    φ.smulRight u * B = (φ.comp B).smulRight u := rfl

theorem rank_one_prod (l : List M) (ne : l ≠ []) (rank : ∀ A ∈ l, RankOneOrZero A) :
    RankOneOrZero l.prod := by
  cases l with
  | nil => contradiction
  | cons A l =>
    obtain ⟨u,φ,rfl⟩ := rank A List.mem_cons_self
    exact ⟨u,φ.comp l.prod,by rw [List.prod_cons]; rfl⟩

variable [FiniteDimensional ℂ V]

theorem rank_one_square {T : M} (h : RankOneOrZero T) : T*T = tr T • T := by
  obtain ⟨u,φ,rfl⟩ := h
  rw [LinearMap.trace_smulRight]
  ext x
  simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply]
  exact smul_comm _ _ _

private theorem duplicate (l : List M) (rank : ∀ A ∈ l, RankOneOrZero A)
    {j i : ℕ} (lt : j < i) (hi : i ≤ l.length) :
    ∃ b : List M, (∀ A ∈ b, A ∈ l) ∧ b.length ≤ l.length ∧
      (l.take i).prod * (l.drop j).prod = tr b.prod • l.prod := by
  let b := (l.drop j).take (i-j)
  have len : b.length = i-j := by simp only [b,List.length_take,List.length_drop]; omega
  have sub : ∀ A ∈ b, A ∈ l := fun A h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  have sq := rank_one_square (rank_one_prod b (by intro e; rw [e,List.length_nil] at len; omega)
    (fun A h => rank A (sub A h)))
  have one : l.take i = l.take j ++ b := by rw [show i = j + (i-j) from (Nat.add_sub_of_le lt.le).symm,List.take_add]
  have two : l.drop j = b ++ l.drop i := by
    have h := List.take_append_drop (i-j) (l.drop j)
    rw [List.drop_drop,Nat.add_sub_of_le lt.le] at h
    exact h.symm
  have total : l.prod = (l.take j).prod * b.prod * (l.drop i).prod := by
    rw [← List.prod_append,← one,← List.prod_append,List.take_append_drop]
  refine ⟨b,sub,by omega,?_⟩
  rw [one,two,List.prod_append,List.prod_append,total,← mul_assoc,mul_assoc _ b.prod b.prod,sq,
    mul_smul_comm,smul_mul_assoc]

theorem rank_one_span (A : M) (l : List M) (rank : ∀ B ∈ A::l, RankOneOrZero B)
    (prior : ∀ x : List M, (∀ B ∈ x, B ∈ A::l) → x.length ≤ l.length →
      IsIntegral ℤ (tr x.prod))
    (bad : ¬ IsIntegral ℤ (tr (A::l).prod)) :
    ∀ U : Submodule ℂ V, (∀ B ∈ A::l, ∀ x, B x ∈ U) → l.length + 1 ≤ finrank ℂ U := by
  obtain ⟨u,φ,rfl⟩ := rank A List.mem_cons_self
  obtain ⟨R,le,ne⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show tr (φ.smulRight u::l).prod ∉ (integralClosure ℤ ℂ).toSubring from bad)
  let ι := Fin (l.length+1)
  let x (i : ι) := (l.drop i.val).prod u
  let f (i : ι) := φ.comp (l.take i.val).prod
  have val (i j : ι) :
      f i (x j) = tr (φ.smulRight u :: (l.take i.val ++ l.drop j.val)).prod := by
    rw [List.prod_cons,product_form,LinearMap.trace_smulRight,List.prod_append]
    rfl
  let z := tr (φ.smulRight u :: l).prod
  have big : 1 < R.valuation z := lt_of_not_ge fun h => ne ((R.valuation_le_one_iff _).mp h)
  have diag (i : ι) : f i (x i) = z := by rw [val,List.take_append_drop]
  have strict (i j : ι) (ij : i.val < j.val) : R.valuation (f i (x j)) < R.valuation z := by
    rw [val]
    apply lt_of_le_of_lt _ big
    rw [R.valuation_le_one_iff]
    apply le
    apply prior
    · intro B h
      rcases List.mem_cons.mp h with e|h
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ ((List.mem_append.mp h).elim List.mem_of_mem_take
        List.mem_of_mem_drop)
    have := j.isLt
    simp only [List.length_cons,List.length_append,List.length_take,List.length_drop]
    omega
  have li := WordBound.independent R (fun i : ι => OrderDual.toDual i)
    (fun _ _ h => h) x f (fun i => by rw [diag]; exact zero_lt_one.trans big)
    (by
      intro i j
      rw [diag]
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (strict i j h).le
      · rw [Fin.ext h,diag]
      obtain ⟨b,sub,len,e⟩ := duplicate l (fun B hb => rank B (List.mem_cons_of_mem _ hb))
        h (Nat.le_of_lt_succ i.isLt)
      have bound : R.valuation (tr b.prod) ≤ 1 := (R.valuation_le_one_iff _).mpr (le
        (prior b (fun B hb => List.mem_cons_of_mem _ (sub B hb)) len))
      rw [val,List.prod_cons,List.prod_append,e,mul_smul_comm,map_smul,smul_eq_mul,map_mul]
      exact mul_le_of_le_one_left zero_le bound)
    (fun i j h => by rw [diag]; exact strict i j h)
  intro U mem
  have hu : u ∈ U := by
    have hn : φ (l.prod u) ≠ 0 := by
      rw [List.prod_cons,product_form,LinearMap.trace_smulRight,LinearMap.comp_apply] at bad
      exact fun e => bad (e ▸ isIntegral_zero)
    have hm := U.smul_mem (φ (l.prod u))⁻¹ (mem _ List.mem_cons_self (l.prod u))
    rwa [LinearMap.smulRight_apply,inv_smul_smul₀ hn] at hm
  have sub (i : ι) : x i ∈ U := by
    unfold x
    cases e : l.drop i.val with
    | nil => simpa using hu
    | cons B t =>
      have hb : B ∈ l.drop i.val := e.symm ▸ List.mem_cons_self
      rw [List.prod_cons,End.mul_apply]
      exact mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_drop hb)) _
  have bound := Submodule.finrank_mono
    (show Submodule.span ℂ (Set.range x) ≤ U from Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩; exact sub i))
  rwa [finrank_span_eq_card li,Fintype.card_fin] at bound

theorem trace_rank_one (S : Set M) (rank : ∀ T ∈ S, RankOneOrZero T)
    (test : ∀ l : List M, (∀ T ∈ l, T ∈ S) → l.length ≤ finrank ℂ V → IsIntegral ℤ (tr l.prod))
    (l : List M) (hl : ∀ T ∈ l, T ∈ S) : IsIntegral ℤ (tr l.prod) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => exact test [] hl (by simp)
    | cons A l =>
      by_contra bad
      have len := rank_one_span A l (fun B h => rank B (hl B h))
        (fun x sub le => ih _ (by simp only [List.length_cons] at hn; omega) x
          (fun B h => hl B (sub B h)) rfl) bad ⊤ (by simp)
      rw [finrank_top] at len
      exact bad (test _ hl len)

end CatLib.Frobenius.RankOneUpdate
