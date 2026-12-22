/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:18:20 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Rules.Duality
public import CatLib.FusionCategory.Pointed.Rank

/-! # The dimension strata of the index-two extension -/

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

abbrev q (i : SimpleClass V) := of i.rep
abbrev u (V : Type 1) [Category.{0} V] [FusionCategory ℂ V] := fusionUnitClass (C:=V) ℂ

theorem qu : q (u V) = 1 := (of_iso (fusionUnitClassRepIso ℂ)).trans of_unit

def r : ℝ := (Real.sqrt 3 + Real.sqrt 7)/2
theorem rm : r * Real.sqrt 3 = δ := (div_eq_iff (by positivity)).mp ratio |>.symm
theorem rr : r * r = 1 + δ := by
  apply mul_right_cancel₀ (show (3:ℝ) ≠ 0 by norm_num)
  calc
    _ = (r * Real.sqrt 3) ^ 2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
    _ = _ := by rw [rm,quadratic]; ring

theorem bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 ∧ 2 < r ∧ r < 3 ∧ δ < 4 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have b := Real.sqrt_nonneg 3
  have c := large
  have e : δ < 4 := by nlinarith [quadratic]
  have t : 0 < r := by unfold r; positivity
  exact ⟨by nlinarith,by nlinarith,by nlinarith [rr],by nlinarith [rr],e⟩

variable [Fintype (SimpleClass V)]
abbrev d (i : SimpleClass V) := fusionFPDim ℂ i.rep
omit [Fintype (SimpleClass V)] in
theorem du : d (u V) = 1 :=
  (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)

structure Frame (V : Type 1) [Category.{0} V] [FusionCategory ℂ V] [Fintype (SimpleClass V)] where
  p : Witt.Product ambient four (Witt.center ℂ V)
  γ : FusionGrading ℂ V Parity
  f : γ.IsFaithful
  x : SimpleClass V
  m : SimpleClass V
  s : Finset (SimpleClass V)
  dx : d x = δ
  dm : d m = Real.sqrt 3
  even : γ.degree x = 1
  count : (univ.filter (fun i => γ.degree i = 1)).card = 4
  small : m ∉ s
  card : s.card = 3
  odd : ∀ l, γ.degree l ≠ 1 ↔ l = m ∨ l ∈ s
  column : ∀ l ∈ s, fusionMultiplicity ℂ m.rep x.rep l.rep = 1 ∧ d l = r

theorem frame (p : Witt.Product ambient four (Witt.center ℂ V)) : Nonempty (Frame V) := by
  obtain ⟨G,γ,ad,lin,⟨mon⟩,⟨ff⟩,f,e⟩ := witness_grading p
  obtain ⟨x,a,h⟩ := neutral_vector γ G ff e
  obtain ⟨m,s,b,n,c,o,w⟩ := odd_simples p γ f x a h
  exact ⟨⟨p,γ,f,x,m,s,h,b,a,even_count γ G ff e,n,c,o,w⟩⟩

namespace Frame
variable (F : Frame V)

def E := (univ.filter (fun i => F.γ.degree i = 1)).erase F.x

theorem rank : F.E.card = 3 := by
  rw [E,card_erase_of_mem (by simp [F.even]),F.count]

theorem unit : u V ∈ F.E := by
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _, F.γ.degree_unit⟩⟩
  intro h
  have w := du (V:=V)
  rw [h,F.dx] at w
  linarith [large]

theorem dim (i) (hi : i ∈ F.E) : d i = 1 := by
  have w := add_sum_erase _ (fun i => d i ^ 2)
    (show F.x ∈ univ.filter (fun i => F.γ.degree i = 1) by simp [F.even])
  change d F.x ^ 2 + ∑ i ∈ F.E, d i ^ 2 = _ at w
  rw [mass F.p F.γ F.f,F.dx] at w
  have le (j : SimpleClass V) : 1 ≤ d j :=
    one_le_fusionFPDim_of_nonzero ℂ j.rep (Simple.not_isZero _)
  have s := sum_le_sum (s:=F.E.erase i) (f:=fun _ => (1:ℝ)) (g:=fun j => d j ^ 2)
    fun j _ => by nlinarith [le j]
  rw [sum_const,card_erase_of_mem hi,F.rank] at s
  norm_num at s
  rw [← add_sum_erase _ _ hi] at w
  nlinarith [le i]

theorem strata (i : SimpleClass V) : i ∈ F.E ∨ i = F.x ∨ i = F.m ∨ i ∈ F.s := by
  by_cases a : F.γ.degree i = 1
  · by_cases e : i = F.x
    · exact .inr (.inl e)
    exact .inl (by simp [E,e,a])
  exact .inr (.inr ((F.odd i).mp a))

theorem dimensions (i : SimpleClass V) :
    (d i = 1 → i ∈ F.E) ∧ (d i = δ → i = F.x) ∧
    (d i = Real.sqrt 3 → i = F.m) ∧ (d i = r → i ∈ F.s) := by
  obtain ⟨a,b,c,e,_⟩ := bounds
  have t := large
  rcases F.strata i with h|h|h|h
  · rw [F.dim i h]; exact ⟨fun _ => h,by intro; linarith,by intro; linarith,by intro; linarith⟩
  · rw [h,F.dx]; exact ⟨by intro; linarith,fun _ => rfl,by intro; linarith,by intro; linarith⟩
  · rw [h,F.dm]; exact ⟨by intro; linarith,by intro; linarith,fun _ => rfl,by intro; linarith⟩
  · rw [(F.column _ h).2]; exact ⟨by intro; linarith,by intro; linarith,by intro; linarith,fun _ => h⟩

theorem self_dual : ∃ v ∈ F.s, fusionDualClass ℂ v = v := by
  have closed (i) (hi : i ∈ F.s) : fusionDualClass ℂ i ∈ F.s :=
    (F.dimensions _).2.2.2 ((fpDim_dualClass ℂ i).trans (F.column i hi).2)
  obtain ⟨i,j,k,ij,ik,jk,h⟩ := card_eq_three.mp F.card
  rw [h] at closed ⊢
  have a := closed i (by simp)
  have b := closed j (by simp)
  have c := closed k (by simp)
  have inv := fusionDualClass_involutive (C:=V) ℂ
  simp only [mem_insert,mem_singleton] at a b c
  by_contra! z
  have ai := z i (by simp)
  have bj := z j (by simp)
  have ck := z k (by simp)
  have := inv i
  have := inv j
  have := inv k
  grind

end Frame

end CatLib.WZW.ExceptionalThree.Rules
