/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:56:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.SourceMonoidal
public import CatLib.HopfAlgebra.Quantum.SL2.WordRelations

/-! # Tensor-generated tilting modules of quantum sl₂

The two generating words are the tensor unit and the two-dimensional
module. Retractions are required to preserve the integer weights and
**every** divided power. This continues to make sense when a quantum
factorial vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open CategoryTheory MonoidalCategory Generators
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] (u : kˣ)

/-- The indexing types of the trivial and the fundamental modules. -/
def fundamentalIndex : Bool → Type
  | false => Fin 1
  | true => Fin 2

/-- Both choices are tensor words, including the empty word. -/
def fundamental : Generators k where
  Label := Bool
  J := fundamentalIndex
  finite b := by cases b <;> simp only [fundamentalIndex] <;> infer_instance
  decEq b := by cases b <;> simp only [fundamentalIndex] <;> infer_instance
  act
    | false => trivial k
    | true => std u
  u := u
  one := false
  unique := inferInstanceAs (Unique (Fin 1))
  unit_ops := ⟨rfl, rfl, rfl, rfl⟩
  unit_power _ _ := rfl
  unit_weight _ := rfl

/-- A tensor-generated tilting module with a finite presentation by
summands. Morphisms are all divided-power intertwiners. -/
abbrev Tilting := Summand (fundamental u)

namespace Tilting

abbrev unit : Tilting u := Summand.generator (fundamental u) false
abbrev standard : Tilting u := Summand.generator (fundamental u) true
abbrev qtrace := Summand.qtrace (fundamental u)
abbrev Quotient := (qtrace u).Quot
abbrev project := (qtrace u).project

variable {u}

/-- A resolution of products with the fundamental module propagates to
every retract of a finite direct sum of tensor powers. -/
theorem resolve (L : Family k) (start : Resolution L (trivial k) 1)
    (base : Resolution L (std u) 1)
    (step : ∀ a, Resolution L (DividedOperators.tensor u (L.act a) (std u)) 1)
    (X : Tilting u) : Resolution L X.act 1 := by
  apply X.presentation.resolve
  · intro b
    change Bool at b
    cases b
    · exact start
    · exact base
  · intro a b
    change Bool at b
    cases b
    · exact Summand.resolve_unit (fundamental u) L a
    · exact step a

end Tilting
end CatLib.QuantumSL2
