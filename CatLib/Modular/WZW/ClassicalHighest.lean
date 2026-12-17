/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:08:08 +08:00
-/
module

public import CatLib.Modular.WZW.SimpleHighest
public import CatLib.Modular.WZW.VectorWedge
public import CatLib.Modular.WZW.Spin

/-! # Simple highest modules for all four classical families

The simple targets of the universal highest modules exist for every
integrable label and are pairwise nonisomorphic. These are objects of
the graded representation category, prior to semisimplification.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

/-- The four classical series with the rank bounds of `DynkinType`. -/
def DynkinType.IsClassical : DynkinType → Prop
  | .A .. | .B .. | .C .. | .D .. => True
  | _ => False

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k) (h : t.IsClassical)

include h in
theorem realizable_classical : Realizable (t.quantumDatum k) a.val := by
  cases t with
  | A => exact a.realizable_A
  | B => exact a.realizable_B
  | C => exact a.realizable_C
  | D => exact a.realizable_D
  | E₆ | E₇ | E₈ | F₄ | G₂ => exact False.elim h

include h in
theorem highestVector_ne_zero_classical : a.highestVector ≠ 0 :=
  (a.realizable_classical h).highestVector_ne_zero

/-- The chosen finite simple graded representation with the prescribed label. -/
abbrev classicalModule : t.WeightModules k := a.simpleModule (a.realizable_classical h)

theorem classicalModule_iso_iff (b : Weight t k) :
    Nonempty (a.classicalModule h ≅ b.classicalModule h) ↔ a = b :=
  a.simpleModule_iso_iff (a.realizable_classical h) (b.realizable_classical h)

/-- The full set of integrable labels embeds in the simple spectrum of
the graded category in every classical type. -/
def classicalSimpleClasses (t : DynkinType) (k : ℕ) (h : t.IsClassical) :
    Weight t k ↪ SimpleClass (t.WeightModules k) where
  toFun a := simpleClasses t k ⟨a, a.realizable_classical h⟩
  inj' _ _ e := congrArg Subtype.val ((simpleClasses t k).injective e)

end Weight
end CatLib.WZW
