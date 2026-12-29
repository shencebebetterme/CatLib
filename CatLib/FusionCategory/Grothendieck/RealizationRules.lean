/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:30:51 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Rank and underlying fusion rules of a realization -/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d}

theorem Realization.rank (P : Realization k h) : Nat.card (SimpleClass P.C) = n :=
  (Nat.card_congr P.labels.symm).trans (Nat.card_fin _)

theorem Realization.relabels [IsAlgClosed k] (P : Realization k h) :
    Relabels (categoryRule k P.C) t := by
  have eq := (categoryTable_relabels k P.labels).symm
  rw [P.table_eq] at eq
  exact eq

end CatLib.FusionTable
