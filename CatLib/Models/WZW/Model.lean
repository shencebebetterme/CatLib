/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:15:13 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes
public import CatLib.Models.WZW.Classical
public import CatLib.Models.WZW.Exceptional
public import CatLib.Models.WZW.EvenOrthogonal
public import CatLib.Models.WZW.OddOrthogonal

/-! # Selecting a concrete WZW model by type and level

The explicit low-rank and low-level models retain precedence. The
quantum-group construction covers every remaining pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW

/-- Select the explicit presentation when one is available. -/
def selectedModel : (t : DynkinType) → (k : ℕ) → Model t k
  | .A 1 _, k => Model.rankOne k
  | .A n h, 1 =>
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    Model.typeA n
  | .E₈, 1 => Model.e8
  | .G₂, 1 => Model.g2
  | .F₄, 1 => Model.f4
  | t, 0 => Model.trivial t
  | t, k => quantumModel t k

/-- The option-valued selector for clients of the original interface.
Every Dynkin type and level now has a model. -/
def model? (t : DynkinType) (k : ℕ) : Option (Model t k) := some (selectedModel t k)

/-- A WZW category at any type and level. The optional proof argument
is retained for compatibility and is always supplied by reflexivity.
Use `quantumModel` for the same construction in every type. -/
def model (t : DynkinType) (k : ℕ) (h : (model? t k).isSome := by rfl) : Model t k :=
  (model? t k).get h

@[simp] theorem model?_eq_some (t : DynkinType) (k : ℕ) :
    model? t k = some (model t k) := rfl

end CatLib.WZW
