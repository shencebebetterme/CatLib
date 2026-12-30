/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:54 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.CyclicComparison
public import CatLib.Classification.RankFive.NearGroupFour.KleinComparison
public import CatLib.FusionCategory.NearGroup.ScalarComparison
public import CatLib.FusionCategory.NearGroup.VacuumLoop
public import CatLib.Models.NearGroupFour.Choices
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Reduction of every rigid recoupling of either near-group row -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionMultiplicity NearGroup TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

def mixedPhase : (s : Shape) → Solution s → ℂ
  | .klein, _ => 1
  | .cyclic, R => (shape .cyclic).gXg R 1 1

variable (s : Shape)

/-- The two coordinates that remain after all label and basis choices. -/
def invariant (R : Solution s) : ℂ × ℂ := ((shape s).cross R 0 0,mixedPhase s R)

def coordinates : Lines s × Unit ≃ Fin 4 := (Equiv.prodUnique _ _).trans (slots s)

/-- The Weyl reduction with its derived scalar equations. -/
structure Reduced (R : Solution s) : Prop where
  form : (shape s).WeylForm R (coordinates s)
  nonzero : (shape s).cross R 0 0 ≠ 0
  constraints : ((shape s).scalars R (coordinates s)).Equations

theorem reduce (R : Solution s) [RigidCategory R.Space] :
    ∃ Q : Solution s, Reduced s Q ∧ IsTensorEquivalent ℂ R.Space Q.Space ∧
      invariant s Q = invariant s R := by
  have self : dual s (shape s).star = (shape s).star := by cases s <;> rfl
  have card : Fintype.card (Lines s) = 4 := (Fintype.card_congr (slots s)).trans (Fintype.card_fin _)
  obtain ⟨nz,ε,sgn,m,irr⟩ :=
    (shape s).vacuum_loop R (dual s) (involutive s) (vacuum_unique s) self
      (by simpa [card] using loop_irrational)
  obtain ⟨u,h,β,t⟩ := (shape s).exists_normalized_weyl R (coordinates s) nz sgn m irr
  have z := t.trans_ne nz
  refine ⟨u • R,⟨h,z,h.scalar_equations z sgn (by rwa [t])⟩,R.change_basis u,
    Prod.ext t ?_⟩
  cases s
  · rfl
  · exact congrFun (congrFun β 1) 1

variable {s} {R Q : Solution s}

theorem Reduced.allowed (r : Reduced s R) : Allowed s (invariant s R) := by
  constructor
  · have m := r.constraints.mass
    rw [Fintype.card_congr (slots s),Fintype.card_fin] at m
    exact_mod_cast m
  cases s
  · rfl
  · exact Cyclic.primitive r.constraints

theorem Reduced.equivalent (r : Reduced s R) (q : Reduced s Q)
    (eq : invariant s R = invariant s Q) : IsTensorEquivalent ℂ R.Space Q.Space := by
  have vac := congrArg Prod.fst eq
  have mix := congrArg Prod.snd eq
  cases s
  · obtain ⟨f,u⟩ := Klein.equivalent r.constraints q.constraints vac
    exact r.form.congr q.form r.nonzero f u
  · obtain ⟨f,u⟩ := Cyclic.equivalent r.constraints q.constraints mix vac
    exact r.form.congr q.form r.nonzero f u

theorem invariant_allowed (R : Solution s) [RigidCategory R.Space] :
    Allowed s (invariant s R) := by
  obtain ⟨_,h,_,e⟩ := reduce s R
  rw [← e]
  exact h.allowed

theorem equivalent_of_invariant [RigidCategory R.Space] [RigidCategory Q.Space]
    (eq : invariant s R = invariant s Q) : IsTensorEquivalent ℂ R.Space Q.Space := by
  obtain ⟨_,h,u,e⟩ := reduce s R
  obtain ⟨_,j,w,a⟩ := reduce s Q
  exact u.trans ((h.equivalent j (e.trans (eq.trans a.symm))).trans w.symm)

end CatLib.NearGroupFour
