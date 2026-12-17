/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:44:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortTriangle

/-! # Exactly one pair of opposite short diagonals has rank one -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

open ArcIndex

theorem six_gaps (size : S.card = 6) {a b c d e f : S}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    Gap a b ∧ Gap b c ∧ Gap c d ∧ Gap d e ∧ Gap e f ∧ CyclicGap f a := by
  have top := below f
  rw [ArcIndex.lt] at ab bc cd de ef
  have gap (i j : S) (h : pos i + 1 = pos j) : Gap i j :=
    ⟨(ArcIndex.lt _ _).mpr (by omega),fun x => by rw [ArcIndex.le,ArcIndex.le]; omega⟩
  exact ⟨gap _ _ (by omega),gap _ _ (by omega),gap _ _ (by omega),gap _ _ (by omega),
    gap _ _ (by omega),.inr ⟨(ArcIndex.lt _ _).mpr (by omega),fun x => by
      have := below x; rw [ArcIndex.le,ArcIndex.le]; omega⟩⟩

theorem opposite_pattern {A B C D E R : Prop}
    (ab : A → B → False) (bc : B → C → False) (cd : C → D → False)
    (de : D → E → False) (ef : E → R → False) (fa : R → A → False)
    (ace : ¬ A → ¬ C → ¬ E → False) (bdf : ¬ B → ¬ D → ¬ R → False) :
    (A ↔ D) ∧ (B ↔ E) ∧ (C ↔ R) ∧ (A ∨ B ∨ C) := by
  tauto

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem pattern (size : S.card = 6) (dim : finrank ℂ B = 6)
    {a b c d e f : S} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    (Thin (F a c) ↔ Thin (F d f)) ∧ (Thin (F b d) ↔ Thin (F e a)) ∧
    (Thin (F c e) ↔ Thin (F f b)) ∧ (Thin (F a c) ∨ Thin (F b d) ∨ Thin (F c e)) := by
  obtain ⟨g,h,i,j,k,l⟩ := six_gaps size ab bc cd de ef
  have p : CyclicFive (T c e) (T d f) (T e a) (T c f) (T d a) := by
    rw [both_swap n r e a,both_swap n r d a]
    exact (sorted_five w.ok (ab.trans bc) cd de ef).rot
  have q : CyclicFive (T d f) (T e a) (T f b) (T d a) (T e b) :=
    circle_five w.ok (.inr (.inr (.inr ⟨ab,bc.trans cd,de,ef⟩)))
  have t : CyclicFive (T e a) (T f b) (T a c) (T e b) (T f c) :=
    circle_five w.ok (.inr (.inr (.inl ⟨ab,bc,cd.trans de,ef⟩)))
  have y := w.hit_next size.ge (.inl j) (.inl k)
  have z := w.hit_next size.ge (.inl k) l
  have u := w.hit_next size.ge l (.inl g)
  have m := w.short g h
  exact opposite_pattern (w.thin_neighbors g h i) (w.thin_neighbors h i j) (w.thin_neighbors i j k)
    (w.thin_turn (.inl j) (.inl k) l (by grind) p y.1 y.2 z.1 z.2)
    (w.thin_turn (.inl k) l (.inl g) (by grind) q z.1 z.2 u.1 u.2)
    (w.thin_turn l (.inl g) (.inl h) (by grind) t u.1 u.2 m.1 m.2)
    (w.short_triangle size dim (.inl g) (.inl h) (.inl i) (.inl j) (.inl k) l)
    (w.short_triangle size dim (.inl h) (.inl i) (.inl j) (.inl k) l (.inl g))

theorem thin_linear (i j : S) : Thin (F i j) ↔ Thin (B.ρ (T i j) - 1) := by
  constructor
  · intro h
    apply Thin.restrict (ρ := B.ρ) (σ := homogeneous β) (LinearMap.inl ℂ B ℂ)
      (fun _ _ e => congrArg Prod.fst e) _ h
    intro g u
    change (B.ρ g u,(0 : ℂ)) = (B.ρ g u - (0 : ℂ) • β g,0)
    simp
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt Finset.card_le_two (by have := w.size; omega))
  simp at ht
  exact fun h => w.rank h ht.1 ht.2

end WindowWitness

def SixPattern {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a b c d e f : S, a < b → b < c → c < d → d < e → e < f →
    (Thin (τ (T a c) - 1) ↔ Thin (τ (T d f) - 1)) ∧
    (Thin (τ (T b d) - 1) ↔ Thin (τ (T e a) - 1)) ∧
    (Thin (τ (T c e) - 1) ↔ Thin (τ (T f b) - 1)) ∧
    (Thin (τ (T a c) - 1) ∨ Thin (τ (T b d) - 1) ∨ Thin (τ (T c e) - 1))

theorem WindowWitness.six_pattern (w : WindowWitness B β x)
    (size : S.card = 6) (dim : finrank ℂ B = 6) : SixPattern B.ρ := by
  intro a b c d e f ab bc cd de ef
  simpa only [w.thin_linear] using w.pattern size dim ab bc cd de ef

end CatLib.Frobenius.External.Chord
