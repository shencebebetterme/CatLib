/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:20:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanStep
public import CatLib.FusionCategory.Frobenius.FanPosition

/-! # Integral word traces on two adjacent fans -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.Fan
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

structure Laws (ρ : Representation ℂ G V) (n : ℕ) (f : Label → G) : Prop where
  edge : ∀ x y, ¬ Commute (f x) (f y) → Edge n x y
  diagram : ∀ i k j, 1 < i → i < k → k < j → j ≤ n →
    ∃ d : Pentagon.Diagram G, d.d = f (U i) ∧ d.c = f (W j) ∧ d.b = f (U k) ∧
      QuasiUnipotent ρ d.a ∧ QuasiUnipotent ρ d.e ∧
      ∀ m, j ≤ m → m ≤ n → Commute (f (W m)) d.a ∧ Commute (f (W m)) d.e

variable {ρ : Representation ℂ G V} {n : ℕ} {f : Label → G}
    (F : Label → End ℂ V) (rank : ∀ t, RankOneOrZero (F t))
    (c : Label → ℂ) (ic : ∀ t, IsIntegral ℤ (c t)) (eq : ∀ t, ρ (f t) = F t + c t • 1 ∨ F t = 0)
    (laws : Laws ρ n f)

include eq in
theorem commute {x : Label} {y : G} (h : Commute (f x) y) : Commute (F x) (ρ y) := by
  have a := h.map ρ
  rcases eq x with e|e
  case inr => rw [e]; exact Commute.zero_left _
  rw [e] at a
  simpa only [add_sub_cancel_right] using a.sub_left ((Commute.one_left _).smul_left (c x))

include rank eq in
theorem ends {j : ℕ} {p : List Label} (o : Outer n j p) {g : G} (q : QuasiUnipotent ρ g)
    (h : ∀ m, j ≤ m → m ≤ n → Commute (f (W m)) g) :
    Ends ρ (p.map F).prod g ∧ Ends ρ (p.map F).prod g⁻¹ := by
  obtain ⟨r,l,s,t,jr,rn,jl,ln,e,u⟩ := o
  have a : (p.map F).prod = (t.map F).prod * F (W l) := by rw [u]; simp
  have b : (p.map F).prod = F (W r) * (s.map F).prod := by rw [e]; simp
  exact ⟨ends_of_neighbors q a b (rank _) (rank _) (commute F c eq (h _ jl ln))
    (commute F c eq (h _ jr rn)),ends_of_neighbors q.inv a b (rank _) (rank _)
    (commute F c eq (h _ jl ln).inv_right) (commute F c eq (h _ jr rn).inv_right)⟩

variable [FiniteDimensional ℂ V]
local notation "T" => (fun l : List Label => tr (List.prod (List.map F l)))

include rank ic eq laws in
theorem path {j i k : ℕ} {p : List Label} (o : Outer n j p)
    (prior : Tests (Set.range F) (p.length + 2))
    (hi : 1 < i) (ik : i < k) (kj : k < j) (jn : j ≤ n) :
    IsIntegral ℤ (T (p ++ [U i,W j,U k])) ∧ IsIntegral ℤ (T (p ++ [U k,W j,U i])) := by
  obtain ⟨d,x,y,z,qa,qe,h⟩ := laws.diagram i k j hi ik kj jn
  have a := ends F rank c eq o qa (fun m r t => (h m r t).1)
  have e := ends F rank c eq o qe (fun m r t => (h m r t).2)
  have m : ∀ A ∈ p.map F, A ∈ Set.range F := by
    intro A hA
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hA
    exact Set.mem_range_self _
  have r : ∀ A ∈ Set.range F, RankOneOrZero A := by rintro _ ⟨t,rfl⟩; exact rank t
  have ne : p.map F ≠ [] := by obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := o; simp [u]
  rcases eq (U i) with ei|ei
  case inr => simp [ei,isIntegral_zero]
  rcases eq (W j) with ej|ej
  case inr => simp [ej,isIntegral_zero]
  rcases eq (U k) with ek|ek
  case inr => simp [ek,isIntegral_zero]
  have b := step m (by rwa [List.length_map]) ρ d r ne
    (Set.mem_range_self (U i)) (Set.mem_range_self (W j)) (Set.mem_range_self (U k))
    (ic (U i)) (ic (W j)) (ic (U k)) (by rw [x,ei]) (by rw [y,ej]) (by rw [z,ek]) a.1 e.1 a.2 e.2
  simpa only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,mul_assoc] using b

include laws in
theorem selected_words (s : Set (End ℂ V)) (r : ∀ A ∈ s, ScalarPlusRankOne A) (two : Tests (Set.range (ρ ∘ f)) 2)
    (sub : s ⊆ Set.range (ρ ∘ f)) (m : ℕ) : Tests s m := by
  have data (i : Label) : ∃ (Y : M) (z : ℂ), RankOneOrZero Y ∧ IsIntegral ℤ z ∧
      (ρ (f i) = Y + z • 1 ∨ Y = 0) ∧ (ρ (f i) ∈ s → ρ (f i) = Y + z • 1) := by
    by_cases ok : ρ (f i) ∈ s
    · obtain ⟨u,b,v,g,h,e,t⟩ := r _ ok
      exact ⟨_,u,⟨v,g,rfl⟩,IsIntegral.of_pow h (by rw [e]; exact isIntegral_one),
        .inl (t.trans (add_comm _ _)),fun _ => t.trans (add_comm _ _)⟩
    exact ⟨0,0,⟨0,0,by ext; simp⟩,isIntegral_zero,.inr rfl,fun h => (ok h).elim⟩
  choose Y z ry iz h hmem using data
  have a : Shift s (Set.range Y) := by
    intro A ha
    obtain ⟨i,rfl⟩ := sub ha
    exact ⟨_,⟨i,rfl⟩,_,iz i,hmem i ha⟩
  have b : Tests (Set.range Y) 2 := by
    intro l hl le
    apply two.extend l _ le
    intro A ha
    obtain ⟨i,rfl⟩ := hl A ha
    rcases h i with e|e
    · have t : Y i = (ρ ∘ f) i + (-z i) • 1 := by
        rw [Function.comp_apply,e,neg_smul,add_neg_cancel_right]
      rw [t]
      exact Combination.add (.mem (Set.mem_range_self _)) (.smul (iz i).neg .one)
    rw [e]
    have t : Combination (Set.range (ρ ∘ f)) ((0 : ℂ) • (1 : M)) := .smul isIntegral_zero .one
    rwa [zero_smul] at t
  apply a.tests
  apply cycle_tests Y ry b
  intro x l lo _ nd chain prior
  have edge (u v : Label) (bad : ¬ Commute (Y u) (Y v)) : Edge n u v := by
    apply laws.edge
    intro t
    have comm := t.map ρ
    rcases h u with a|a
    case inr => exact bad (by rw [a]; exact Commute.zero_left _)
    rcases h v with b|b
    case inr => exact bad (by rw [b]; exact Commute.zero_right _)
    rw [a,b] at comm
    exact bad (commute_deviations comm)
  obtain ⟨i,k,j,p,hi,hk,ne,ij,kj,jn,o,len,e⟩ := position Y lo nd (chain.imp edge)
  rw [len] at prior
  exact (congrArg (IsIntegral ℤ) e).mpr (by
    rcases ne.lt_or_gt with ik|ki
    · exact (path Y ry z iz h laws o prior hi ik kj jn).1
    exact (path Y ry z iz h laws o prior hk ki ij jn).2)

include laws in
theorem words (r : ∀ t, ScalarPlusRankOne (ρ (f t))) (two : Tests (Set.range (ρ ∘ f)) 2)
    (m : ℕ) : Tests (Set.range (ρ ∘ f)) m :=
  selected_words laws _ (by rintro _ ⟨t,rfl⟩; exact r t) two le_rfl m

end CatLib.Frobenius.RankOneUpdate.Fan
