/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:58 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionRing.Table.Subrings

/-! # The based subring of a full fusion subcategory -/

@[expose] public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    {n m : ℕ} [NeZero n] [NeZero m] (e : Fin n ≃ SimpleClass C) (he : e 0 = fusionUnitClass k)

attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory

include he in
/-- Numbering the simple objects of a fusion subcategory gives a based subring of
the ambient multiplication table, including the vanishing of all external coefficients. -/
theorem categoryTable_contains (f : Fin m ≃ SimpleClass S.Category)
    (hf : f 0 = fusionUnitClass k) :
    (categoryTable k e).Contains (categoryTable k f) := by
  let j := f.trans S.simpleEquiv
  let a (i : Fin m) := e.symm (j i).val
  have ea (i : Fin m) : e (a i) = (j i).val := e.apply_symm_apply _
  refine ⟨a, e.injective ?_, fun i l h => j.injective (Subtype.ext ?_),
    fun i l r => ?_, fun i l r ext => ?_⟩
  · rw [ea,he]
    change (S.simpleEquiv (f 0)).val = _
    rw [hf, S.unit_label]
  · rw [← ea, ← ea, h]
  · simp only [categoryTable, ea]
    exact (S.multiplicity _ _ _).symm
  · simp only [categoryTable, ea]
    by_contra h
    let y : S.Label := ⟨e r, S.mul _ _ _ (j i).property (j l).property h⟩
    exact ext (j.symm y) (e.injective (by rw [ea, j.apply_symm_apply]))

include he in
/-- A recognition result for the fusion subcategory can use any labeling. -/
theorem contains_of_relabels {t : FusionTable m} {d : Fin m → Fin m} (h : t.Laws 0 d)
    (r : FusionTable.Relabels (categoryRule k S.Category) t) :
    (categoryTable k e).Contains t := by
  obtain ⟨f,hf⟩ := r.symm
  have eq : categoryTable k f = t := by
    funext i j l
    exact (hf i j l).symm
  exact eq ▸ S.categoryTable_contains e he f (h.simple_labels k f eq).1

end CatLib.ClosedSimpleClasses
