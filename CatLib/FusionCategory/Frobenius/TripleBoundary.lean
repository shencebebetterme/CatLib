/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:59:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IncidentPrimitive

/-! # Boundary detection from triples of marks

Failure on a simple coefficient system requires a triple of marks
whose interval twists have a common fixed space of codimension at
least two. In particular the previous rank threshold improves by
one mark, including the equality case in every even size.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk.Cuts Disk.Intervals Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S
open Module

namespace Chord
variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

theorem generated (K : Subgroup P) (h : ∀ i j : S, i < j → edge n r i j ∈ K) : ⊤ ≤ K := by
  have le : P ≤ K.map (orderedMoving (n := n) r 1 S).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    let u : S := ⟨i,hi⟩
    let w : S := ⟨j,hj⟩
    exact ⟨_,h u w ij,edge_val _ _ (show u < w from ij)⟩
  intro g _
  obtain ⟨x,hx,e⟩ := le g.property
  exact (show x = g from Subtype.ext e) ▸ hx

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible)
include ok size irr

theorem matching_joint (h : Matching (fun i j : S => B.ρ.toHomUnits (edge n r i j))) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  apply bad
  apply global_of_edges B b 0
  intro i j ij
  let x := edge n r i j
  have central (g : P) : Commute (B.ρ g) (B.ρ x) := by
    let K := (Subgroup.centralizer {B.ρ.toHomUnits x}).comap B.ρ.toHomUnits
    have le : ⊤ ≤ K := by
      apply generated
      intro k l kl
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (commute ok size B.ρ.toHomUnits h k l i j kl ij).eq
    exact congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp
      (show B.ρ.toHomUnits g ∈ Subgroup.centralizer {B.ρ.toHomUnits x} from le (Subgroup.mem_top g)))
  let L : Subrepresentation B.ρ := {
    toSubmodule := LinearMap.ker (B.ρ x - 1)
    apply_mem_toSubmodule := by
      intro g v hv
      have e : B.ρ x v = v := sub_eq_zero.mp hv
      change B.ρ x (B.ρ g v) - B.ρ g v = 0
      rw [← End.mul_apply,← (central g).eq,End.mul_apply,e,sub_self] }
  rcases eq_bot_or_eq_top L with t|t
  · exfalso
    have fixed (v : B) (e : B.ρ x v = v) : v = 0 := by
      have hv : v ∈ L.toSubmodule := sub_eq_zero.mpr e
      rw [t] at hv
      exact hv
    exact bad (boundary_of_single_twist r ok size B
      ⟨(i,j),i.property,j.property,ij⟩ (by simpa only [x,edge,dite_eq_left ij] using fixed) b hb)
  · obtain ⟨v,hv⟩ := local_edges B b ok size hb {i.val,j.val}
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    have e : B.ρ x v = v := sub_eq_zero.mp (show v ∈ L.toSubmodule by rw [t]; trivial)
    have z : B.ρ x v - v = b x := hv i j ij (by simp) (by simp)
    change B.ρ x 0 - 0 = b x
    rw [map_zero,sub_self,← z,e,sub_self]

theorem small_joint (small : SmallTriple B) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  exact bad (matching_joint B ok size irr (matching_of_failure B b ok size hb small bad) b hb)

theorem even_joint (rank : 2 * finrank ℂ B + 2 ≤ S.card) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  by_cases small : SmallTriple B
  · exact small_joint B ok size irr small
  unfold SmallTriple at small
  push Not at small
  obtain ⟨T,_,card,lt⟩ := small
  exact boundary_fixed_space r ok size B T (by omega)

omit irr [FiniteDimensional ℂ B] in
theorem nontrivial_of_failure (b : cocycles₁ B)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) : ¬ ∀ g v, B.ρ g v = v := by
  intro h
  apply bad
  apply global_of_edges B b 0
  intro i j ij
  obtain ⟨v,hv⟩ := local_edges B b ok size hb {i.val,j.val}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  have e := hv i j ij (by simp) (by simp)
  unfold Solves at e ⊢
  rw [h,sub_self] at e ⊢
  exact e

end Chord

/-- In the equality case, use simple summands and the five-endpoint identity. -/
theorem boundary_rank_le {d : ℕ} (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (rank : 2*d + 2 ≤ S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub
  exact Chord.even_joint C ok size irr (by omega)

/-- A residual test needs a triple on which the simultaneous fixed
space has codimension at least two. Together with the fixed-space
inequalities this forces at most 2d+1 active marks in rank d. -/
def TripleTestsIn (m n r : ℕ) (upper : ℕ → ℕ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → m ≤ S.card →
    ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
      B.ρ.IsIrreducible → S.card ≤ upper (finrank ℂ B) →
      (∀ T ⊆ S, S.card ≤ T.card + 2 * finrank ℂ (fixedOnMarks B T) + 2) →
      (∃ T ⊆ S, T.card ≤ 3 ∧ finrank ℂ (fixedOnMarks B T) + 2 ≤ finrank ℂ B) →
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B

abbrev TripleTestsFrom (m n r : ℕ) := TripleTestsIn m n r (fun d => 2*d+1)
abbrev TripleTests := TripleTestsFrom 5

theorem orderedBoundaryAt_iff_triples : OrderedBoundaryAt n r ↔ TripleTests n r := by
  rw [orderedBoundaryAt_iff_fixed]
  refine ⟨fun h T ok size B _ irr _ bound _ => h T ok size B irr bound,?_⟩
  intro h T ok size B _ irr bound
  by_cases small : Chord.SmallTriple B
  · exact Chord.small_joint B ok size irr small
  unfold Chord.SmallTriple at small
  push Not at small
  obtain ⟨U,sub,card,lt⟩ := small
  exact h T ok size B irr (by dsimp only; have := bound U sub; omega) bound ⟨U,sub,card,by omega⟩

end CatLib.Frobenius.External
