/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:40:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairSupport

/-! # A central operator in an odd family of pair-supported equations

Away from the one exceptional mark, only the disjoint pairs can act.
If all exceptional edges touch one pair they form a single block with it.
Otherwise the exceptional edges act through one common hyperplane.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]


structure PairLaws (F : α → α → End ℂ E) : Prop where
  symm : ∀ x y, F x y = F y x
  diag : ∀ x, F x x = 0
  period : ∀ x y, ∃ r : ℕ, 0 < r ∧ (F x y + 1)^r = 1
  touch : ∀ x y z, Commute (F x y) (F x z)
  blocks : ∀ (U W : α → Prop) (m : α),
    (∀ x, U x → ¬ W x) → ¬ U m → ¬ W m →
    (∀ x y, U x → W y → F x y = 0) →
    (∀ x, U x → F x m = 0) → (∀ y, W y → F y m = 0) →
    ∀ a b c d, U a → U b → W c → W d → Commute (F a b) (F c d)

namespace PairFrame

variable {v : α → E} {F : α → α → End ℂ E} (p : PairFrame v F)
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (laws : PairLaws F)

theorem apart {i j : p.I} (ne : i ≠ j) (x : α) (a : p.Ends i x) : ¬ p.Ends j x :=
  fun b => ne (p.ends_unique a b)

include support
theorem across {i j : p.I} (ne : i ≠ j) {x y : α} (a : p.Ends i x) (b : p.Ends j y) :
    F x y = 0 := by
  by_contra h
  obtain ⟨k,u,w⟩ := p.off support (p.ends_ne a) (p.ends_ne b) h
  exact ne ((p.ends_unique a u).trans (p.ends_unique w b))

include laws

theorem paired (i : p.I) (x y : α) (hx : x ≠ p.z) (hy : y ≠ p.z) :
    Commute (F (p.a i) (p.b i)) (F x y) := by
  by_cases h : F x y = 0
  · rw [h]; exact Commute.zero_right _
  obtain ⟨j,a,b⟩ := p.off support hx hy h
  by_cases e : i = j
  · subst j
    rcases a with rfl|rfl
    · exact laws.touch _ _ _
    rw [laws.symm (p.a i)]
    exact laws.touch _ _ _
  obtain ⟨k,ki,kj⟩ := p.many i j
  have c : p.Ends k (p.a k) := .inl rfl
  exact laws.blocks (p.Ends i) (p.Ends j) (p.a k) (p.apart e) (p.apart ki _ c)
    (p.apart kj _ c) (fun _ _ u w => p.across support e u w)
    (fun _ u => p.across support ki.symm u c) (fun _ u => p.across support kj.symm u c)
    _ _ _ _ (.inl rfl) (.inr rfl) a b

theorem triple (j : p.I) (only : ∀ x, F p.z x ≠ 0 → p.Ends j x) :
    ∃ i : p.I, ∀ x, Commute (F (p.a i) (p.b i)) (F p.z x) := by
  obtain ⟨i,ij,_⟩ := p.many j j
  obtain ⟨k,ki,kj⟩ := p.many i j
  have c : p.Ends k (p.a k) := .inl rfl
  have vanish {l : p.I} (ne : l ≠ j) {x} (a : p.Ends l x) : F p.z x = 0 := by
    by_contra bad
    exact p.apart ne x a (only x bad)
  let W (x) := x = p.z ∨ p.Ends j x
  refine ⟨i,fun x => ?_⟩
  by_cases h : F p.z x = 0
  · rw [h]; exact Commute.zero_right _
  refine laws.blocks (p.Ends i) W (p.a k) ?_ (p.apart ki _ c)
    (not_or.mpr ⟨p.ends_ne c,p.apart kj _ c⟩) ?_ (fun _ u => p.across support ki.symm u c)
    ?_ _ _ _ _ (.inl rfl) (.inr rfl) (.inl rfl) (.inr (only x h))
  · exact fun y a => not_or.mpr ⟨p.ends_ne a,p.apart ij y a⟩
  · rintro u w a (rfl|b)
    · rw [laws.symm]; exact vanish ij a
    exact p.across support ij a b
  · rintro y (rfl|b)
    · exact vanish kj c
    exact p.across support kj.symm b c

theorem central_star (x : α) (nx : F p.z x ≠ 0) :
    ∃ i : p.I, ∀ y, Commute (F (p.a i) (p.b i)) (F p.z y) := by
  by_cases single : ∃ j : p.I, ∀ y, F p.z y ≠ 0 → p.Ends j y
  · obtain ⟨j,hj⟩ := single
    exact p.triple support laws j hj
  have kill (y : α) (ny : F p.z y ≠ 0) (i : p.I) : F p.z y (v (p.b i)) = 0 := by
    obtain ⟨j,hj⟩ := p.partner (x := y) (by rintro rfl; exact ny (laws.diag _))
    push Not at single
    obtain ⟨w,nw,hw⟩ := single j
    exact p.stars support (fun ⟨k,a,b⟩ => hw ((p.ends_unique a hj) ▸ b)) nw i
  obtain ⟨j,hj⟩ := p.partner (x := x) (by rintro rfl; exact nx (laws.diag _))
  have c : Commute (F (p.a j) (p.b j)) (F p.z x) := by
    rw [laws.symm p.z x]
    rcases hj with rfl|rfl
    · exact laws.touch _ _ _
    rw [laws.symm (p.a j)]
    exact laws.touch _ _ _
  refine ⟨j,fun y => ?_⟩
  by_cases ny : F p.z y = 0
  · rw [ny]; exact Commute.zero_right _
  obtain ⟨r,hr,per⟩ := laws.period p.z x
  obtain ⟨t,h⟩ := star_multiple _ _ p.total _ _
    (by rintro _ ⟨i,rfl⟩; exact kill x nx i) (by rintro _ ⟨i,rfl⟩; exact kill y ny i)
    (laws.touch p.z x y) (p.star support nx) hr per
  rw [h]
  exact c.smul_right t

include p in
theorem central (bad : ∀ i, ∃ j, F i j (v i) ≠ 0) :
    ∃ a b, F a b ≠ 0 ∧ ∀ x y, Commute (F a b) (F x y) := by
  obtain ⟨x,h⟩ := bad p.z
  obtain ⟨i,c⟩ := p.central_star support laws x (by
    intro e; rw [e] at h; exact h rfl)
  refine ⟨p.a i,p.b i,?_,fun u w => ?_⟩
  · intro e
    have m := p.active i
    rw [e] at m
    exact m rfl
  by_cases a : u = p.z
  · rw [a]; exact c w
  by_cases b : w = p.z
  · rw [b,laws.symm u]; exact c u
  exact p.paired support laws i u w a b

end PairFrame

end CatLib.Frobenius.Boundary
