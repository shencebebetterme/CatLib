/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:10:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedWindows
public import CatLib.NumberTheory.IntegralPowerSums
public import Mathlib.RepresentationTheory.Basic

/-! # A finite spectrum criterion for integral traces

In dimension d it suffices to test the eigenvalues of products of at
most d² generators. For a shortest failure at a valuation, maximize
the value of the trace and break ties lexicographically. Of the first
d²+1 windows of length d²(d−1), two must coincide by linear independence.
Their overlap gives a d-th power of a block of length at most d².
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordBound
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A : ValuationSubring ℂ)

local notation "v" => A.valuation
local notation "M" => End ℂ V
variable (τ : End ℂ V →ₗ[ℂ] ℂ)
local notation "d" => finrank ℂ V

def weight (l : List G) := A.valuation (τ (ρ l.prod))

private def insertAt (a b : List G) : M →ₗ[ℂ] ℂ :=
  τ.comp ((LinearMap.mulRight ℂ (ρ b.prod)).comp (LinearMap.mulLeft ℂ (ρ a.prod)))

omit [FiniteDimensional ℂ V] in
private theorem insert_val (a b x : List G) :
    v (insertAt ρ τ a b (ρ x.prod)) = weight ρ A τ (a ++ x ++ b) := by
  simp only [weight,List.prod_append,map_mul]
  rfl

variable {s : Finset G} {l : List G}

private theorem repeated [LinearOrder G] (hl : letters s l) (big : 1 < weight ρ A τ l)
    (best : ∀ z : List G, z.length = l.length → letters s z →
      weight ρ A τ z ≤ weight ρ A τ l ∧ (z < l → weight ρ A τ z < weight ρ A τ l))
    (k : ℕ) (long : d^2 + k ≤ l.length) :
    ∃ i j : ℕ, i < j ∧ j ≤ d^2 ∧ window l k i = window l k j := by
  let ι := Fin (d^2 + 1)
  let u (i : ι) := l.take i.val
  let b (i : ι) := (l.drop i.val).drop k
  let X (i : ι) := window l k i.val
  have len (i : ι) : (X i).length = k := by
    have := i.isLt
    simp only [X,window,List.length_take,List.length_drop]
    omega
  have split (i : ι) : u i ++ X i ++ b i = l := by
    simp only [u,b,X,window,List.append_assoc,List.take_append_drop]
  have cmp (i j : ι) : weight ρ A τ (u i ++ X j ++ b i) ≤ weight ρ A τ l ∧
      (X j < X i → weight ρ A τ (u i ++ X j ++ b i) < weight ρ A τ l) := by
    have e := congrArg List.length (split i)
    simp only [List.length_append,len] at e
    have h := best (u i ++ X j ++ b i) (by simp only [List.length_append,len,e]) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · rcases List.mem_append.mp h with a|a
        · exact hl _ (List.mem_of_mem_take a)
        exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_take a))
      exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_drop h)))
    exact ⟨h.1,fun lt => h.2 ((replace_lt lt ((len j).trans (len i).symm) (u i) (b i)).trans_eq
      (split i))⟩
  by_contra! fail
  have inj : Function.Injective X := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (fail _ _ h (Nat.le_of_lt_succ j.isLt) eq).elim
    · exact Fin.ext h
    exact (fail _ _ h (Nat.le_of_lt_succ i.isLt) eq.symm).elim
  have li := independent A X inj (fun i => ρ (X i).prod)
    (fun i => insertAt ρ τ (u i) (b i))
    (fun i => by rw [insert_val,split]; exact zero_lt_one.trans big)
    (fun i j => by rw [insert_val,insert_val,split]; exact (cmp i j).1)
    (fun i j => by rw [insert_val,insert_val,split]; exact (cmp i j).2)
  have h := li.fintype_card_le_finrank
  simp only [ι,Fintype.card_fin,finrank_linearMap,← sq] at h
  omega

private theorem by_power (hl : letters s l)
    (prior : ∀ z : List G, z.length < l.length → letters s z → weight ρ A τ z ≤ 1)
    (short : ∀ x : List G, letters s x → x.length ≤ d^2 →
      ∀ μ, End.HasEigenvalue (ρ x.prod) μ → v μ ≤ 1)
    {k i j : ℕ} (long : d^2 + k ≤ l.length) (enough : d^2*(d-1) ≤ k)
    (ij : i < j) (le : j ≤ d^2) (same : window l k i = window l k j) :
    weight ρ A τ l ≤ 1 := by
  let p := j-i
  let L := l.drop i
  let x := L.take p
  let a := l.take i
  let b := L.drop (p*d)
  have pd : p*d ≤ L.length := by
    have h := (Nat.mul_le_mul_right (d-1) (show p ≤ d^2 by unfold p; omega)).trans enough
    rw [show p*d = p*(d-1) + p - p*(1-d) by
      have := Nat.mul_sub_left_distrib p d 1
      have := Nat.mul_sub_left_distrib p 1 d
      omega]
    simp only [L,List.length_drop]
    unfold p at *
    omega
  have hx : letters s x := fun _ h => hl _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have lx : x.length ≤ d^2 := by simp only [x,List.length_take,p]; omega
  have block (m : ℕ) (hm : m ≤ d) :
      v (insertAt ρ τ a b ((ρ x.prod)^m)) = weight ρ A τ (a ++ L.take (p*m) ++ b) := by
    have h := repeat_prod L p k m (slide ij same)
      ((Nat.mul_le_mul (show p ≤ d^2 by unfold p; omega) (Nat.sub_le_sub_right hm 1)).trans enough)
    rw [← map_pow,show x.prod^m = _ from h.symm,insert_val]
  have total : a ++ L.take (p*d) ++ b = l := by
    simp only [a,L,b,List.append_assoc,List.take_append_drop]
  have result := power_bound A (ρ x.prod) (insertAt ρ τ a b) (short x hx lx) (by
    intro m hm
    rw [block m hm.le]
    apply prior
    · have sm := Nat.mul_lt_mul_of_pos_left hm (show 0 < p by unfold p; omega)
      have e := congrArg List.length total
      simp only [List.length_append,List.length_take] at e ⊢
      omega
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · rcases List.mem_append.mp h with z|z
      · exact hl _ (List.mem_of_mem_take z)
      exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_take z))
    exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_drop h)))
  rwa [block _ le_rfl,total] at result

/-- A uniform bound for a linear functional follows from the same bound
on lengths below d³ and a spectrum test through length d². -/
theorem uniform (base : ∀ x : List G, letters s x → x.length < d^2 + d^2*(d-1) →
      weight ρ A τ x ≤ 1)
    (short : ∀ x : List G, letters s x → x.length ≤ d^2 →
      ∀ μ, End.HasEigenvalue (ρ x.prod) μ → v μ ≤ 1)
    (w : List G) (hw : letters s w) : weight ρ A τ w ≤ 1 := by
  let : LinearOrder G := linearOrderOfSTO WellOrderingRel
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_contra! bad
    obtain ⟨z,len,hz,grow,best⟩ := extremal (weight ρ A τ) s w hw
    have big := bad.trans_le grow
    have long : d^2 + d^2*(d-1) ≤ z.length :=
      le_of_not_gt fun lt => big.not_ge (base z hz lt)
    obtain ⟨i,j,ij,le,same⟩ := repeated ρ A τ hz big best _ long
    exact big.not_ge (by_power ρ A τ hz
      (fun y hy h => ih _ (hy.trans_eq (len.trans hn)) y h rfl) short long le_rfl ij le same)

end CatLib.Frobenius.WordBound
