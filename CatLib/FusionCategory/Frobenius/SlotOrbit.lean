/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TransportSlotBasis
public import CatLib.FusionCategory.Frobenius.PathCoefficients
public import CatLib.FusionCategory.FusionMultiplicity.Symbols

/-! # Gauge orbits and marked tensor functors for rigid forms

For arbitrary slot multiplicities, a linear tensor equivalence preserving
simple labels gives the vertex gauge carrying one recoupling to the other.
The argument only needs full faithfulness once line isomorphisms are fixed.
-/

@[expose] public section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open CatLib.Recoupling Semisimple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
attribute [local instance] RigidForm.fusion line_simple

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P Q : N.RigidForm k)
    (F : P.Space ⥤ Q.Space) [F.Monoidal] [F.Full] [F.Faithful] [F.Additive] [F.Linear k]
    (j : ∀ a, F.obj (P.line a) ≅ Q.line a)

theorem transported_forward (a b c d : I) (x : Path I M) :
    leftIn Q (transportedSlots P Q F j) a b c d x ≫
      (α_ (Q.line a) (Q.line b) (Q.line c)).hom =
    ∑ y, P.data.F a b c d x y • rightIn Q (transportedSlots P Q F j) a b c d y := by
  have t : leftIn P (slotBasis N k) a b c d x ≫ (α_ (P.line a) (P.line b) (P.line c)).hom =
      ∑ y, P.data.F a b c d x y • rightIn P (slotBasis N k) a b c d y :=
    left_forward P a b c d P.data x
  rw [← map_leftIn,t,mapTree_sum]
  simp_rw [map_rightIn]

theorem gauge_of_transport (hu : j N.unit = (Functor.Monoidal.εIso F).symm) :
    gauge (transportedSlots P Q F j) • Q.data = P.data := by
  apply Rules.Recoupling.ext
  intro a b c d
  ext x y
  let B := transportedSlots P Q F j
  change (gauge B • Q.data).F a b c d x y = P.data.F a b c d x y
  rw [← forward_coeff Q a b c d B (normalized_transport P Q F j hu) x y y.property,
    ← Category.assoc,transported_forward,Preadditive.sum_comp,Finset.sum_eq_single y.val]
  · rw [Linear.smul_comp,right_orthogonal Q B a b c d y y y.property,ite_eq_left rfl]
    exact (simpleScalar k (Q.line d)).apply_symm_apply _
  · intro t _ ht
    rw [Linear.smul_comp,right_orthogonal Q B a b c d t y y.property,ite_eq_right ht,smul_zero]
  · simp

omit [IsAlgClosed k] [F.Full] [F.Faithful] [F.Additive] [F.Linear k] in
/-- Fix the component at the unit before reading off the gauge matrices. -/
theorem unit_lines (h : ∀ a, Nonempty (F.obj (P.line a) ≅ Q.line a)) :
    ∃ j : ∀ a, F.obj (P.line a) ≅ Q.line a, j N.unit = (Functor.Monoidal.εIso F).symm := by
  classical
  let j : ∀ a, F.obj (P.line a) ≅ Q.line a :=
    fun a => if ha : a = N.unit then by subst a; exact (Functor.Monoidal.εIso F).symm
             else (h a).some
  exact ⟨j,by simp [j]⟩

/-- Recover a normalized gauge from an equivalence respecting simple lines. -/
theorem exists_gauge_of_lines (h : ∀ a, Nonempty (F.obj (P.line a) ≅ Q.line a)) :
    ∃ u : N.VertexGauge k, u • Q.data = P.data := by
  obtain ⟨j,unit⟩ := unit_lines P Q F h
  exact ⟨_,gauge_of_transport P Q F j unit⟩

end CatLib.Frobenius.BraidCoordinates
