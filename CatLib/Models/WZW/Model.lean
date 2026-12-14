module

public import CatLib.Models.WZW.Classical
public import CatLib.Models.WZW.Exceptional
public import CatLib.Models.WZW.EvenOrthogonal
public import CatLib.Models.WZW.OddOrthogonal

/-! # Selecting a concrete WZW model by type and level

The four classical families and E₆, E₇, F₄ and G₂ are available at all
levels. The explicit low-rank and low-level models retain precedence.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW

/-- Select a concrete model. In overlapping cases the all-level
rank-one construction takes precedence. -/
def model? : (t : DynkinType) → (k : ℕ) → Option (Model t k)
  | .A 1 _, k => some (Model.rankOne k)
  | .A n h, 1 =>
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    some (Model.typeA n)
  | .E₈, 1 => some Model.e8
  | .G₂, 1 => some Model.g2
  | .F₄, 1 => some Model.f4
  | t, 0 => some (Model.trivial t)
  | .A n h, k =>
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    some (Model.quantumA n k)
  | .B n h, k => some (Model.quantumB n k h)
  | .C n h, k => some (Model.quantumC n k h)
  | .D n h, k => some (Model.quantumD n k h)
  | .E₆, k => some (Model.quantumE6 k)
  | .E₇, k => some (Model.quantumE7 k)
  | .F₄, k => some (Model.quantumF4 k)
  | .G₂, k => some (Model.quantumG2 k)
  | _, _ => none

/-- Select one of the implemented models by Dynkin type and level.
For example, `model (.A 2) 1` gives the pointed category with three simples. -/
def model (t : DynkinType) (k : ℕ) (h : (model? t k).isSome := by rfl) : Model t k :=
  (model? t k).get h

end CatLib.WZW
