/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:14:52 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.TensorCategory.Semisimple.GrothendieckRing

/-! # Products and actual duality maps in a numbered fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory MonoidalCategory GrothendieckRing
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n} (l : t.Laws u d)
    (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin n ≃ SimpleClass C) (h : categoryTable k e = t)

include h in
/-- Expand a tensor product using the supplied numbering. -/
theorem tensor_class (i j : Fin n) :
    of ((e i).rep ⊗ (e j).rep) = ∑ r, (t i j r : ℤ) • of (e r).rep := by
  let := Fintype.ofEquiv _ e
  rw [of_eq_sum_simples k,← e.sum_comp,← h]
  rfl

namespace Laws

/-- The marked tensor unit, identified with the actual unit object. -/
def unitRepIso : (e u).rep ≅ 𝟙_ C :=
  eqToIso (congrArg SimpleClass.rep (l.simple_labels k e h).1) ≪≫ fusionUnitClassRepIso k

/-- Duality on a self-dual marked simple, with no choice of pivotal structure. -/
abbrev selfPairing (i : Fin n) (self : d i = i) : ExactPairing (e i).rep (e i).rep :=
  let p : e i = fusionDualClass k (e i) := (congrArg e self).symm.trans ((l.simple_labels k e h).2 i)
  exactPairingCongrRight (X := (e i).rep)
    (eqToIso (congrArg SimpleClass.rep p) ≪≫ fusionDualClassRepIso k (e i))

end Laws
end CatLib.FusionTable
