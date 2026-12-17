/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261213_Chen_PivotalFusion2Categories.Impl.Bimodules
public import CatLib.TwoCategory.Modules.CenterCompletion
public import CatLib.TwoCategory.Structural.Witt.Relation

/-! # The obstruction after adjoining module categories

Quan Chen, [Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1),
Corollary 3.1. We use the regular condensation embedding of the delooping
into modules and prove the obstruction there. Triviality of the Witt class
is the input to the final higher Morita step in the paper.
-/

@[expose] public section
noncomputable section
namespace CatLib.Chen
open CategoryTheory TwoCategory TwoCategory.StateSum FusionCenter
attribute [local instance] centerRigid

variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]

/-- The center and vector spaces admit a complete central action
of their folded product, the regular-module test for Witt equivalence. -/
theorem center_related_vec :
    Structural.Related (Witt.center ℂ C) (Witt.vec ℂ) :=
  (Structural.related_iff _ _).mpr ((Witt.center_zero ℂ C).trans Witt.vec_zero.symm)

/-- Corollary 3.1 with the two LWZ properties explicit. The center
delooping has spherical planar traces and generates its module bicategory
by condensations. No compatible planar structure exists on that target. -/
theorem corollary_3_1 (h : ¬ AdmitsPivotalStructure C)
    (p : PivotalStructure (Center C)) (hp : p.IsSpherical) :
    ModCat.CenterCompletionObstruction ℂ C ∧
      Structural.Related (Witt.center ℂ C) (Witt.vec ℂ) :=
  ⟨ModCat.center_completion_obstruction ℂ C h p hp, center_related_vec C⟩

variable {C} {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]

/-- Apply the same braided-center witness to both counterexample
arguments. The reverse convention for the braiding does not affect
the monoidal functor along which the spherical pivot is restricted. -/
theorem obstructions_of_unique_charge
    (E : letI := reverseBraiding (Center C)
         LinearBraidedEquivalence ℂ (Center C) D)
    [Subsingleton (PivotalStructure D)] (j : PivotalStructure D) (hs : j.IsSpherical)
    (hj : pivotalCentralCharge j = -1) :
    Connected (BimCat ℂ C) ∧ FinitePresemisimple ℂ (BimCat ℂ C) ∧
    (¬ ∃ P : Planar (BimCat ℂ C), Nonempty (Compatible P)) ∧
    ModCat.CenterCompletionObstruction ℂ C ∧
    Structural.Related (Witt.center ℂ C) (Witt.vec ℂ) := by
  have charge (q : PivotalStructure D) : pivotalCentralCharge q ≠ 1 := by
    rw [Subsingleton.elim q j, hj]
    norm_num
  have h : ¬ AdmitsPivotalStructure C :=
    fun ⟨p⟩ => (no_pivot_of_reverse_center_charge E charge).false p
  obtain ⟨conn,fin,np⟩ := theorem_A_obstruction C h
  refine ⟨conn,fin,np,?_⟩
  let := reverseBraiding (Center C)
  exact corollary_3_1 C h (j.restrict E.equiv.functor) (hs.restrict E.equiv.functor)

end CatLib.Chen
