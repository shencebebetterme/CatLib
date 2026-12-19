/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:06:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundaryWalk
public import CatLib.FusionCategory.Frobenius.NormalizedBoundary

/-! # Descent from the normalization to the subgroup of boundary walks -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

open groupCohomology Boundary
variable (T : Transport X G) (A : Rep.{0} ℂ G)

open External
variable {J : Type} {Z : J → Type} [∀ j, TopologicalSpace (Z j)] (f : ∀ j, C(Z j,X))
  (o : X)

theorem period_group (b : cocycles₁ A) (p : Q x y) :
    period (fromGroup T A b) p = b (T.label p) := by
  induction p with | mk p => rfl

theorem period_sub (a c : cycles T A) (p : Q x y) :
    period (a - c) p = period a p - period c p := by
  induction p with | mk p => rfl

theorem period_exact (u : X → A) (p : Q x y) :
    period (coboundary T A u) p = A.ρ (T.label p) (u x) - u y := by
  induction p with | mk p => rfl

/-- One primitive works simultaneously for every loop assembled from
the components, even if none of the components contains the basepoint. -/
theorem walk_primitive (s : Representatives T A f) (b : cocycles₁ A)
    (h : ∀ j, pullback T A (f j) (realize T A (H1π A b)) = 0) :
    TrivialAlong b (walkGroup T f o).subtype := by
  let a := realize T A (H1π A b)
  have he : fromGroup T A b - s.choose a ∈ LinearMap.range (coboundary T A) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change classOf T A _ = 0
    rw [map_sub,s.section_eq,← realize_apply,sub_self]
  obtain ⟨u,hu⟩ := he
  refine ⟨u o,?_⟩
  rintro ⟨g,p,hp,rfl⟩
  change A.ρ (T.label p) (u o) - u o = b (T.label p)
  rw [← period_exact T A u p,hu,period_sub,period_group,
    s.period_eq_zero T A f a h hp,sub_zero]

variable [∀ j, PathConnectedSpace (Z j)] (z : ∀ j, Z j)

theorem descend (s : Representatives T A f) (b : cocycles₁ A)
    (h : ∀ j, TrivialAlong b ((T.pull (f j)).loops (z j))) :
    TrivialAlong b (walkGroup T f o).subtype := by
  apply walk_primitive T A f o s b
  intro j
  apply (comparison _ _ (z j)).injective
  rw [map_zero,component_restriction,restrictH1_apply]
  exact (trivialAlong_iff _ _).mp (h j)

/-- It suffices that the walks see the kernel of a finite quotient. -/
theorem joint_of_walks {F : Type} [Group F] [Finite F] (q : G →* F)
    (gen : q.ker ≤ walkGroup T f o)
    (rep : ∀ (B : Rep.{0} ℂ G) [FiniteDimensional ℂ B], B.ρ.IsSemisimpleRepresentation →
      Nonempty (Representatives T B f)) :
    JointRestriction (fun j => (T.pull (f j)).loops (z j)) := by
  intro B _ ss b hb
  obtain ⟨v,hv⟩ := descend T B f o z (rep B ss).some b
    (fun j => (trivialAlong_iff _ _).mpr (hb j))
  exact finite_restriction b q ⟨v,fun g => hv ⟨g,gen g.property⟩⟩

end CatLib.Frobenius.PathGeometry
