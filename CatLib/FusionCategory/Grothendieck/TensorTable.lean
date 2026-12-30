/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:13 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Relabeling the tables of tensor-equivalent realizations -/

@[expose] public section
namespace CatLib.FusionTable.Realization
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v u' v' w

variable {k : Type w} [Field k] [IsAlgClosed k] {m n : ℕ}
  {s : FusionTable m} {t : FusionTable n}

/-- Neither the ranks nor the universes of the two realizations need
to be identified in advance. -/
theorem relabels_of_tensor {a d b e} {h : s.Laws a d} {g : t.Laws b e}
    (P : Realization.{u,v,w} k h) (Q : Realization.{u',v',w} k g)
    (w : IsTensorEquivalent k P.C Q.C) : Relabels s t := by
  let := Fintype.ofEquiv _ P.identification.indices
  let := Fintype.ofEquiv _ Q.identification.indices
  obtain ⟨E,mon,add,lin⟩ := (isTensorEquivalent_iff k P.C Q.C).mp w
  rw [← P.categoryTable_indices,← Q.categoryTable_indices,
      ← categoryTable_of_equivalence (k := k) E P.identification.indices]
  exact (categoryTable_relabels k _).trans (categoryTable_relabels k _).symm

/-- In a fixed rank this is the standard isomorphism relation. -/
theorem isomorphic_of_tensor {r : FusionTable n} {a d b e}
    {h : r.Laws a d} {g : t.Laws b e}
    (P : Realization.{u,v,w} k h) (Q : Realization.{u',v',w} k g)
    (w : IsTensorEquivalent k P.C Q.C) : r.Isomorphic t :=
  P.relabels_of_tensor Q w

end CatLib.FusionTable.Realization
