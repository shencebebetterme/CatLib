/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:13:11 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionRing.Table.Restriction

@[expose] public section

/-! # Restricting a numbering of simple classes -/

noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) {m n : ℕ} (e : Fin n ≃ SimpleClass C) (f : Fin m ↪ Fin n)
    (hf : ∀ i, S.mem (e i) ↔ i ∈ Finset.univ.map f)

/-- Number the simple classes of a full fusion subcategory by the
selected indices in an ambient numbering. -/
def restrictedLabels : Fin m ≃ SimpleClass S.Category := by
  let g : Fin m → S.Label := fun j => ⟨e (f j), (hf _).mpr (Finset.mem_map.mpr
    ⟨j, Finset.mem_univ _, rfl⟩)⟩
  refine (Equiv.ofBijective g ⟨?_,?_⟩).trans S.simpleEquiv.symm
  · exact fun _ _ h => f.injective (e.injective (congrArg Subtype.val h))
  · rintro ⟨i,h⟩
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ((hf a).mp h)
    exact ⟨j,rfl⟩

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem restrictedLabels_val (j : Fin m) :
    (S.simpleEquiv (S.restrictedLabels e f hf j)).val = e (f j) := by
  simp [restrictedLabels]

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem categoryTable_restrictedLabels :
    categoryTable k (S.restrictedLabels e f hf) = (categoryTable k e).restrict f := by
  funext i j l
  unfold categoryTable
  rw [S.multiplicity, S.restrictedLabels_val, S.restrictedLabels_val, S.restrictedLabels_val]
  rfl

end CatLib.ClosedSimpleClasses
