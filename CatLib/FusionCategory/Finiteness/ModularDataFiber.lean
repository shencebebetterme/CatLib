/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:34:27 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedRank
public import CatLib.FusionCategory.Finiteness.ModularRank
public import CatLib.Modular.DataEquiv

/-! # Fibers of the modular-data map

For positive complex modular categories the S-matrix and twist descend to
braided equivalence classes. At fixed rank all fibers are finite.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory FusionCenter
universe u
variable {n : ℕ}

/-- The positive ribbon models of a given rank. -/
abbrev Positive (n : ℕ) := {X : ModularRankModel.{u} n // PositiveRibbon X.twist}

namespace Positive

/-- Numbering is auxiliary and need not be respected by equivalences. -/
def braided (n : ℕ) : Setoid (Positive.{u} n) :=
  LinearBraidedEquivalence.familySetoid ℂ (fun X => X.1.carrier)

/-- Match the two matrices by a common permutation of simple labels. -/
def data (n : ℕ) : Setoid (Positive.{u} n) where
  r X Y := Nonempty (ModularDataEquiv ℂ X.1.twist Y.1.twist)
  iseqv := ⟨fun _ => ⟨.refl ℂ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Classes (n : ℕ) := Quotient (braided.{u} n)
abbrev Data (n : ℕ) := Quotient (data.{u} n)

def classOf (X : Positive n) : Classes n := Quotient.mk _ X

/-- Map braided equivalence classes to modular data. Positivity makes
preservation of the ribbon structure automatic. -/
def modularData : Classes.{u} n → Data.{u} n :=
  Quotient.map id fun X Y ⟨E⟩ => ⟨X.property.modularDataEquiv Y.property E⟩

@[simp]
theorem classOf_eq {X Y : Positive.{u} n} :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence ℂ X.1.carrier Y.1.carrier) :=
  Quotient.eq

theorem modularData_eq {X Y : Positive.{u} n} :
    modularData (classOf X) = modularData (classOf Y) ↔
      Nonempty (ModularDataEquiv ℂ X.1.twist Y.1.twist) :=
  Quotient.eq

theorem modularData_surjective : Function.Surjective (modularData.{u} (n := n)) := by
  intro d
  obtain ⟨X,rfl⟩ := Quotient.exists_rep d
  exact ⟨classOf X, rfl⟩

theorem finite_classes (n : ℕ) : Finite (Classes.{u} n) := by
  apply finite_braided_quotient_of_rank_le (n := n) (fun X : Positive n => X.1.carrier)
  intro X
  exact le_of_eq ((Nat.card_congr X.1.numbering.symm).trans (Nat.card_fin _))

theorem finite_data (n : ℕ) : Finite (Data.{u} n) := by
  let := finite_classes.{u} n
  exact Finite.of_surjective _ modularData_surjective

/-- All positive modular categories with the specified data, considered up to
linear braided equivalence. -/
abbrev Fiber (d : Data.{u} n) := {x : Classes.{u} n // modularData x = d}

theorem finite_fiber (d : Data.{u} n) : Finite (Fiber d) := by
  let := finite_classes.{u} n
  infer_instance

end Positive
end CatLib.ModularRankModel
