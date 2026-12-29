/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:25:16 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Reading the unit and duality from a numbered multiplication table -/

@[expose] public section
namespace CatLib.FusionTable.Laws
open CategoryTheory

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}

/-- The multiplication tensor determines the two pieces of based-ring structure. -/
theorem unit_dual {v : Fin n} {b : Fin n → Fin n} (h : t.Laws u d) (g : t.Laws v b) :
    u = v ∧ d = b := by
  have e := (h.leftUnit v u).symm.trans (g.rightUnit u u)
  have x : v = u := by simpa using e
  subst v
  refine ⟨rfl, funext fun i => ?_⟩
  simpa using (h.coeff_unit i (b i)).symm.trans (g.coeff_unit i (b i))

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- An identification on products already identifies the unit and every dual. -/
theorem simple_labels (h : t.Laws u d) (e : Fin n ≃ SimpleClass C) (g : categoryTable k e = t) :
    e u = fusionUnitClass k ∧ ∀ i, e (d i) = fusionDualClass k (e i) := by
  classical
  let := Fintype.ofEquiv (Fin n) e
  have l := categoryTable_laws k e
  rw [g] at l
  obtain ⟨a,b⟩ := h.unit_dual l
  simp [a,b]

end CatLib.FusionTable.Laws
