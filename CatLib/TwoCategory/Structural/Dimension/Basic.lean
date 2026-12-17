/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:13:46 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Loop
public import CatLib.TwoCategory.Structural.Connected.Morita

/-! # Dimension of a finite presemisimple 2-category

Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, Proposition 1.2.27, Definition 1.2.28 and Proposition 1.2.29.

The relation on simple objects is existence of a nonzero 1-cell. The
categorical dimension of the loop category is constant on this relation,
by Morita invariance. Each component contributes the reciprocal of this
common dimension. Only finitely many components are required. The empty
case is kept separate in the nonvanishing theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false

section Components
variable (k : Type*) [Field k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- The class `[X]` of a simple object in `π₀(B)`. -/
def componentOf (X : B) [s : SimpleObject X] : Components k B :=
  Quotient.mk _ ⟨X, s⟩

theorem componentOf_eq_iff (X Y : B) [SimpleObject X] [SimpleObject Y] :
    componentOf k X = componentOf k Y ↔ Linked X Y :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem componentOf_eq {X Y : B} [SimpleObject X] [SimpleObject Y]
    (e : Bicategory.Equivalence X Y) : componentOf k X = componentOf k Y :=
  (componentOf_eq_iff k X Y).mpr ⟨e.hom, fun z => Simple.not_isZero (𝟙 X)
    (((postcomp X e.inv).map_isZero z).of_iso e.unit)⟩

/-- Finitely many simple objects up to equivalence suffice for component finiteness. -/
theorem FiniteSimpleObjects.finiteComponents (h : FiniteSimpleObjects B) :
    Finite (Components k B) := by
  obtain ⟨n, D, s, rep⟩ := h
  apply Finite.of_surjective (fun i => Quotient.mk (componentSetoid k B) ⟨D i, s i⟩)
  intro c
  induction c using Quotient.inductionOn with
  | _ X =>
    obtain ⟨i, ⟨e⟩⟩ := rep X.val X.property
    let := s i
    let := X.property
    exact ⟨i, componentOf_eq k e⟩

/-- Connectedness is equivalent to having at most one component.
The convention includes the empty case. -/
theorem connected_iff_subsingleton_components :
    Connected B ↔ Subsingleton (Components k B) := by
  constructor
  · intro h
    constructor
    intro a b
    induction a using Quotient.inductionOn with
    | _ X =>
      induction b using Quotient.inductionOn with
      | _ Y => exact Quotient.sound (h X.1 Y.1 X.2 Y.2)
  · intro h X Y _ _
    exact (componentOf_eq_iff k X Y).mp (h.elim _ _)

end Components

instance FiniteSemisimple.finiteComponents (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FiniteSemisimple k B] : Finite (Components k B) :=
  (FiniteSemisimple.finiteSimples (k := k)).finiteComponents k

section Dimension
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- The diagonal case of Douglas–Reutter 1.2.27. A nonzero 1-cell
between simples provides the Morita witness for their loop categories. -/
theorem Linked.loopDim_eq {X Y : B} [SimpleObject X] [SimpleObject Y] (h : Linked X Y) :
    loopDim k X = loopDim k Y := by
  let := endFusion k X
  let := endFusion k Y
  exact FusionCategory.intrinsicDim_morita (h.morita k)

/-- Dimension of the loops at any representative of a component. -/
def componentDim : Components k B → k :=
  Quotient.lift (fun X => letI := X.property; loopDim k X.1)
    (fun X Y h => by
      let := X.property
      let := Y.property
      exact Linked.loopDim_eq k h)

@[simp] theorem componentDim_componentOf (X : B) [SimpleObject X] :
    componentDim k (componentOf k X) = loopDim k X := rfl

theorem componentDim_totallyPositive (c : Components k B) :
    IsTotallyPositiveAlgebraic (componentDim k c) := by
  induction c using Quotient.inductionOn with
  | _ X =>
    let := X.property
    exact loopDim_totallyPositive k X.1

theorem componentDim_ne_zero (c : Components k B) : componentDim k c ≠ 0 :=
  (componentDim_totallyPositive k c).ne_zero

variable (B) [Finite (Components k B)]

/-- Douglas–Reutter 1.2.28. A component represented by `X` contributes
`(loopDim k X)⁻¹` exactly once, independently of its number of simple objects. -/
def dimension : k := by
  letI := Fintype.ofFinite (Components k B)
  exact ∑ c : Components k B, (componentDim k c)⁻¹

theorem dimension_eq_sum [s : Fintype (Components k B)] :
    dimension k B = ∑ c : Components k B, (componentDim k c)⁻¹ := by
  unfold dimension
  rw [Subsingleton.elim (Fintype.ofFinite (Components k B)) s]

/-- Evaluate the invariant on any enumeration of the components. -/
theorem dimension_eq_sum_equiv {ι : Type*} [Fintype ι] (e : ι ≃ Components k B) :
    dimension k B = ∑ i, (componentDim k (e i))⁻¹ := by
  let := Fintype.ofFinite (Components k B)
  exact (Equiv.sum_comp e (fun c => (componentDim k c)⁻¹)).symm

/-- Positivity holds after every complex embedding of the algebraic part
of the field. There is no chosen embedding of the whole ground field. -/
theorem dimension_totallyPositive [Nonempty (Components k B)] :
    IsTotallyPositiveAlgebraic (dimension k B) := by
  let := Fintype.ofFinite (Components k B)
  exact IsTotallyPositiveAlgebraic.sum fun c : Components k B =>
    (componentDim_totallyPositive k c).inv

/-- Douglas–Reutter 1.2.29 for nonempty component sets. -/
theorem dimension_ne_zero [Nonempty (Components k B)] : dimension k B ≠ 0 :=
  (dimension_totallyPositive k B).ne_zero

theorem dimension_eq_zero_iff : dimension k B = 0 ↔ IsEmpty (Components k B) := by
  refine ⟨fun h => ⟨fun c => ?_⟩, fun h => ?_⟩
  · let : Nonempty (Components k B) := ⟨c⟩
    exact dimension_ne_zero k B h
  · let := Fintype.ofFinite (Components k B)
    rw [dimension_eq_sum]
    simp

/-- In the connected case a single simple object suffices to compute the dimension. -/
theorem dimension_of_connected (h : Connected B) (X : B) [SimpleObject X] :
    dimension k B = (loopDim k X)⁻¹ := by
  let := (connected_iff_subsingleton_components k).mp h
  let : Unique (Components k B) := ⟨⟨componentOf k X⟩, fun _ => Subsingleton.elim _ _⟩
  rw [dimension_eq_sum, Fintype.sum_unique]
  rfl

end Dimension
end CatLib.TwoCategory
