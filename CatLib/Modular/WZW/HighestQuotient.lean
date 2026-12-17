/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:11:54 +08:00
-/
module

public import CatLib.Modular.WZW.DividedPowers
public import CatLib.HopfAlgebra.Quantum.HighestQuotient

/-! # Cyclic highest-vector modules at the WZW parameter

For each alcove label we have a universal object in the category of
all modules over the restricted specialization. Its maps to a finite
representation correspond to highest vectors satisfying the divided
power string bounds. Only the vacuum quotient is identified here as
a finite-dimensional representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false

variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- The universal quotient by the left ideal of the WZW label. -/
abbrev highestQuotient : ModuleRep ℂ (t.restricted k) :=
  Lusztig.highestQuotient (t.quantumDatum k) a.val

/-- The class of the identity of the restricted specialization. -/
abbrev highestVector : a.highestQuotient.V :=
  Lusztig.highestVector (t.quantumDatum k) a.val

theorem highestVector_cyclic (y : a.highestQuotient.V) :
    ∃ r, a.highestQuotient.ρ r a.highestVector = y :=
  Lusztig.highestVector_cyclic _ _ y

/-- The first excluded lowering power is still below the first
vanishing quantum factorial, including for short simple roots. -/
theorem firstExcluded_lt_rootOrder (i : Fin t.rank) : a.val i + 1 < t.rootOrder k i := by
  have h := (t.coord_le_level _ i).trans a.property
  have d := t.one_lt_dualCoxeter
  exact lt_of_lt_of_le (show a.val i + 1 < k + t.dualCoxeter by omega)
    (Nat.le_mul_of_pos_left _ (Nat.div_pos
      (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing i)) (t.d_pos i)))

/-- Vectors that obey the label's exact torus, raising and lowering relations. -/
abbrev IsHighest (X : FiniteModuleRep ℂ (t.restricted k)) (x : X.V) :=
  BoundedHighest (t.quantumDatum k) a.val X x

/-- The universal property in the category of all modules. -/
abbrev highestHomEquiv (X : FiniteModuleRep ℂ (t.restricted k)) :
    (a.highestQuotient ⟶ X.asModuleRep) ≃ {x : X.V // a.IsHighest X x} :=
  Lusztig.highestHomEquiv (t.quantumDatum k) a.val X

variable {X : FiniteModuleRep ℂ (t.restricted k)} {x : X.V}

/-- Every vector obeying the generator relations admits a unique intertwiner. -/
theorem existsUnique_highestLift (h : a.IsHighest X x) :
    ∃! f : a.highestQuotient ⟶ X.asModuleRep,
      (ModuleRep.linear f).hom a.highestVector = x := by
  refine ⟨Lusztig.highestLift _ _ h, Lusztig.highestLift_vector _ _ h, ?_⟩
  intro f hf
  exact Lusztig.highest_hom_ext _ _ f _ (hf.trans (Lusztig.highestLift_vector _ _ h).symm)

/-- A cyclic target is a quotient of this module. -/
theorem highestLift_surjective (h : a.IsHighest X x) (cyclic : ∀ y : X.V, ∃ r, X.ρ r x = y) :
    Function.Surjective (ModuleRep.linear ((a.highestHomEquiv X).symm ⟨x,h⟩)).hom :=
  Lusztig.highestLift_surjective _ _ h cyclic

/-- The universal module at the zero label is the trivial representation. -/
def highestQuotientVacuumIso (t : DynkinType) (k : ℕ) :
    (vacuum t k).highestQuotient ≅ (FiniteModuleRep.unit ℂ (t.restricted k)).asModuleRep :=
  Lusztig.highestQuotientZeroIso (t.quantumDatum k)

theorem highestVector_vacuum_ne_zero (t : DynkinType) (k : ℕ) :
    (vacuum t k).highestVector ≠ 0 := Lusztig.highestVector_zero_ne_zero (t.quantumDatum k)

end CatLib.WZW.Weight
