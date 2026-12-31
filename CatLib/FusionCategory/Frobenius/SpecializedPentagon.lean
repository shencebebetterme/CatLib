/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:00:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedRows

/-! # Specializing the span condition with shared four-point coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 265000

open Sphere Hodge Hodge.Weighted External groupCohomology
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace Problem
open Sample

variable (d : Sample r V)

theorem on_columns :
    Vectors (fun p : Ordered r 4 × Row r => equation d (d.column p.1) p.2)
      (fun s p => equation (sample d s) ((sample d s).column p.1) p.2) := by
  apply row_vectors (v := fun i => equation d (d.column i))
    (w := fun s i => equation (sample d s) ((sample d s).column i))
  · simp only [equation,column,level,zero_smul,sub_zero]
    exact (((four d).reindex fun _ : Ordered r 4 => Four.zero r).act (on_four d)).sub (on_four d)
  · simp only [equation,column,level,zero_smul,sub_zero]
    have u := (coboundary d).reindex (Prod.fst (β := Ordered r 4))
    exact (((four d).reindex Prod.snd).act u).sub u
  · exact ((coboundary d).reindex (Four.turnPair r)).sub (coboundary d)
  · intro e
    simp only [equation,column,level,zero_smul]
    exact Vectors.zero
  · intro e
    simp only [equation,column,level,zero_smul]
    exact Vectors.zero
  intro e
  exact ((on_five d).reindex (side r e)).sub
    ((on_five d).reindex fun g => side r e (Four.turnPair r g))

theorem on_nodes :
    Vectors (fun p : Vertex V × Row r => primitive d (directions V p.1) p.2)
      (fun s p => primitive (sample d s) (directions V p.1) p.2) := by
  apply row_vectors (v := fun i => primitive d (directions V i))
    (w := fun s i => primitive (sample d s) (directions V i))
  · exact Vectors.zero
  · exact Vectors.zero
  · exact Vectors.zero
  · intro e
    have a := directions_fixed (V := V) (first e)
    exact (((five d).reindex fun _ : Vertex V => x r e).act a).sub a
  · intro e
    have a := directions_fixed (V := V) (last e)
    exact (((five d).reindex fun _ : Vertex V => y r e).act a).sub a
  intro e
  exact (directions_fixed (first e)).sub (directions_fixed (last e))

theorem on_rhs :
    Vectors (fun p : Unit × Row r => equation d (rhs V) p.2)
      (fun s p => equation (sample d s) (rhs V) p.2) := by
  apply row_vectors (v := fun _ : Unit => equation d (rhs V))
    (w := fun s _ => equation (sample d s) (rhs V))
  · simp only [equation,rhs,level,diff,map_zero,sub_zero,neg_smul,one_smul,sub_neg_eq_add,zero_add]
    exact (on_four d).reindex (fun _ : Unit => Four.zero r)
  · simp only [equation,rhs,level,diff,map_zero,sub_zero,neg_smul,one_smul,sub_neg_eq_add,zero_add]
    exact (coboundary d).reindex (Prod.snd (α := Unit))
  · simp only [equation,rhs,sub_zero]
    exact Vectors.zero
  · intro e
    simp only [equation,rhs,level,neg_smul,one_smul]
    exact ((on_five d).reindex fun _ : Unit => x r e).neg
  · intro e
    simp only [equation,rhs,level,neg_smul,one_smul]
    exact ((on_five d).reindex fun _ : Unit => y r e).neg
  intro e
  exact Vectors.zero

theorem entries :
    Tracks (fun p : (Ordered r 4 ⊕ Vertex V) × Idx V × Row r => columns d p.1 p.2)
      (fun s p => columns (sample d s) p.1 p.2) := by
  apply Tracks.split
  · exact scalar_rows (v := fun i => equation d (d.column i))
      (w := fun s i => equation (sample d s) ((sample d s).column i)) (on_columns d)
  exact scalar_rows (v := fun i => primitive d (directions V i))
    (w := fun s i => primitive (sample d s) (directions V i)) (on_nodes d)

theorem targets : Tracks (L d (rhs V)) (fun s => L (sample d s) (rhs V)) := by
  have k := scalar_rows (v := fun _ : Unit => equation d (rhs V))
    (w := fun s _ => equation (sample d s) (rhs V)) (on_rhs d)
  exact k.reindex (fun p : Idx V × Row r => ((),p))

/-- The relation tests every four-point group element, using the same
finitely many coefficients in each row. -/
theorem in_span_iff :
    ∀ᶠ s in atTop, (sample d s).InSpan ↔ d.InSpan := by
  simp only [in_span]
  exact (targets d).columns_iff (entries d) (space d) (mem_space d)

end Problem

end CatLib.Frobenius.AlgebraicPoints
