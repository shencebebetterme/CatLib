/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:57:22 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Restriction
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Closed subrules inside a category with a prescribed fusion table -/

@[expose] public section
namespace CatLib.FusionTable.Laws
open CategoryTheory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {m n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}

/-- A closed subset of the table gives an actual fusion subcategory.
The numbering restricts along the indicated inclusion on simple labels. -/
theorem subcategory (laws : t.Laws u d) (e : Fin n ≃ SimpleClass C) (h : categoryTable k e = t)
    (f : Fin m ↪ Fin n) (closed : t.Closed u d (Finset.univ.map f)) :
    ∃ (S : ClosedSimpleClasses k C) (a : Fin m ≃ SimpleClass S.Category),
      categoryTable k a = t.restrict f ∧ ∀ i, (S.simpleEquiv (a i)).val = e (f i) := by
  obtain ⟨unit,dual⟩ := laws.simple_labels k e h
  let S : ClosedSimpleClasses k C := {
    mem := fun x => e.symm x ∈ Finset.univ.map f
    unit := by rw [← unit,e.symm_apply_apply];exact closed.1
    dual := by
      intro x hx
      obtain ⟨i,rfl⟩ := e.surjective x
      rw [← dual,e.symm_apply_apply]
      exact closed.2.1 i (by simpa using hx)
    mul := by
      intro x y z hx hy hz
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      obtain ⟨l,rfl⟩ := e.surjective z
      rw [e.symm_apply_apply]
      exact closed.2.2 i (by simpa using hx) j (by simpa using hy) l (by rw [← h];exact hz) }
  have m (i) : S.mem (e i) ↔ i ∈ Finset.univ.map f := by simp [S]
  exact ⟨S,S.restrictedLabels e f m,(S.categoryTable_restrictedLabels e f m).trans
    (congrArg (fun v => FusionTable.restrict v f) h),S.restrictedLabels_val e f m⟩

end CatLib.FusionTable.Laws
