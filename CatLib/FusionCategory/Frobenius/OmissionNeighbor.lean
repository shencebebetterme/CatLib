/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:37:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OmissionResidual

/-! # The short twist image with a neighboring twist held fixed -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r

/-- The input to the short twist may be chosen fixed by the opposite
short twist in the four-mark interval. -/
def oppositeFixed (i m l : S) :=
  fixed B i m ⊓ LinearMap.ker (changeMap B m l)

def refined (i m j l : S) :=
  possible B i j ⊓ (oppositeFixed B i m l).map (changeMap B i j)

variable {B} {l i m j : S} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (s : Section B) (w : WindowWitness B b x) (size : 6 ≤ S.card)

def Four (l i m j : S) : Prop :=
  (CyclicGap l i ∧ CyclicGap i m ∧ CyclicGap m j) ∨
  (CyclicGap j m ∧ CyclicGap m i ∧ CyclicGap i l)

theorem Four.reverse (h : Four l i m j) : Four j m i l := h.symm

include w in
omit [FiniteDimensional ℂ B] in
theorem Section.both_short (h : Four l i m j) (a : invisible B) :
    ∃ z : B, (z,a) ∈ s.solutions ({i,m} : Set S)ᶜ ∧
      changeMap B i j z = s.lift a (T i j) ∧ changeMap B m l z = s.lift a (T m l) := by
  by_cases e : a = 0
  · subst a
    exact ⟨0,Submodule.zero_mem _,by simp; rfl,by simp; rfl⟩
  have loc := s.localClass a
  choose y hy using omitted B (s.lift a) w.ok w.size loc
  have u : WindowWitness B (s.lift a) y :=
    ⟨w.level,w.ok,w.size,w.irr,loc,fun t => e (Subtype.ext ((s.eq a).symm.trans t)),hy⟩
  rcases h with ⟨li,im,mj⟩|⟨jm,mi,il⟩
  · obtain ⟨z,hz,h₁,h₂⟩ := u.adjacent_primitive li im mj
    rw [u.rules.symm l m] at h₁
    exact ⟨z,fun p q hp hq => (zero_iff _ _ _).mp (hz p q hp hq),
      (zero_iff _ _ _).mp h₂,(zero_iff _ _ _).mp h₁⟩
  obtain ⟨z,hz,h₁,h₂⟩ := u.adjacent_primitive jm mi il
  rw [u.rules.symm j i] at h₁
  rw [Set.pair_comm] at hz
  exact ⟨z,fun p q hp hq => (zero_iff _ _ _).mp (hz p q hp hq),
    (zero_iff _ _ _).mp h₁,(zero_iff _ _ _).mp h₂⟩

include w in
omit [FiniteDimensional ℂ B] in
theorem Section.lands (h : Four l i m j) (t : s.solutions {a | a ≠ i}) :
    s.error i j t ∈ refined B i m j l := by
  rcases t with ⟨⟨v,a⟩,hv⟩
  have prim : Primitive B i (s.lift a) v := hv
  refine ⟨prim.mem_possible w.ok w.size (s.localClass a) j,?_⟩
  obtain ⟨z,hz,ij,ml⟩ := s.both_short w h a
  have mi : m ≠ i := h.elim (fun g => g.2.1.ne.symm) (fun g => g.2.1.ne)
  have li : l ≠ i := h.elim (fun g => g.1.ne) (fun g => g.2.2.ne.symm)
  refine ⟨z-v,⟨?_,?_⟩,?_⟩
  · intro p q pi qi pm qm
    have eq : B.ρ (T p q) z - z = s.lift a (T p q) :=
      hz p q (by simp [pi,pm]) (by simp [qi,qm])
    rw [map_sub,eq_add_of_sub_eq eq,eq_add_of_sub_eq (prim p q pi qi),add_sub_add_left_eq_sub]
  · change changeMap B m l (z-v) = 0
    rw [map_sub,ml]
    exact sub_eq_zero.mpr (prim m l mi li).symm
  rw [map_sub,ij]
  rfl

include w size in
theorem refined_bound (h : Four l i m j) :
    finrank ℂ (fixed B i i) + finrank ℂ (invisible B) ≤ finrank ℂ (refined B i m j l) := by
  let := finite B w.ok w.size w.level w.irr
  obtain ⟨t⟩ := hasSection B
  have inj : Function.Injective (t.error i j) := by
    rcases h with ⟨_,im,mj⟩|⟨jm,mi,_⟩
    · exact t.error_injective w size (CyclicGap.two w.size im mj) (.inl im) (.inl mj)
    exact t.error_injective w size (CyclicGap.two w.size jm mi).symm (.inr mi) (.inr jm)
  have test : Function.Injective ((t.error i j).codRestrict _ (t.lands w h)) :=
    fun _ _ e => inj (congrArg Subtype.val e)
  rw [← t.single_count w.ok w.size i]
  exact LinearMap.finrank_le_finrank_of_injective test

end CatLib.Frobenius.External.Chord.Defect
