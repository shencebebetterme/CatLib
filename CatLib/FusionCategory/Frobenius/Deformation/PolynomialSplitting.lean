/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:46:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialDetection
public import CatLib.FusionCategory.Frobenius.GenericSplitting

/-! # Stability of semisimplicity via trace rank
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
open Axes Growth.Torus groupCohomology
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Axes V]
    {R : Ω → Representation ℂ G V} {S : Set G}

variable [FiniteDimensional ℂ V]

theorem trace_axes (f : End ℂ V) :
    LinearMap.trace ℂ V f = ∑ i, coord i (f (vec i)) := by
  have e : f = ∑ i, (Axes.coord (X := V) i).smulRight (f (vec i)) := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simpa only [map_sum,map_smul,LinearMap.smulRight_apply] using congrArg f (total v).symm
  conv => lhs; rw [e]
  simp only [map_sum,LinearMap.trace_smulRight]

theorem Family.trace {f : Ω → End ℂ V} (h : Family x f) :
    Entry x (fun w => LinearMap.trace ℂ V (f w)) := by
  simp_rw [trace_axes]
  exact Entry.sum (u := fun w i => coord i (f w (vec i))) (fun i => h (i,i))

theorem Action.semisimple (h : Action x R) (z) :
    ∀ᶠ w in around x z, (R w).IsSemisimpleRepresentation ↔ (R z).IsSemisimpleRepresentation := by
  obtain ⟨D,b,_,a,l⟩ := exists_linearIndependent' ℂ (R z)
  let := l.finite
  let := Fintype.ofFinite D
  let u (w) := R w ∘ b
  let v (w) := testRows (R w) b ∘ u w
  have m (i) : Family x (fun w => v w i) := by
    apply Family.fun_iff.mpr
    intro j
    have q := (h (b j * b i)).trace
    simp_rw [map_mul] at q
    exact q
  filter_upwards [Family.rank (a := fun w => R w) h z,
    Family.independent (a := u) (fun i => h (b i)) z,
    Family.independent (a := v) m z] with w t i j
  have f := i.mpr l
  have e : Submodule.span ℂ (range (u w)) = Submodule.span ℂ (range (R w)) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (range_comp_subset_range _ _))
    rw [t,← a]
    exact (linearIndependent_iff_card_eq_finrank_span.mp f).symm.trans
      (linearIndependent_iff_card_eq_finrank_span.mp l)
  exact (trace_test e f).trans (j.trans (trace_test a l).symm)

end CatLib.Frobenius.Deformation
