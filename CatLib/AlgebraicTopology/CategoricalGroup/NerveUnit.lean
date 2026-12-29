/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:48:54 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.NerveSection
public import CatLib.AlgebraicTopology.CategoricalGroup.Unit

/-! # Weak units of the monoidal nerve of a categorical group
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory MonoidalCategory CategoricalGroup
variable {M : Type*} [Category* M] [MonoidalCategory M]
    (h : IsCategoricalGroup M) {n : ℕ}

/-- The products of a categorical group with no extra choices of
representatives. The only possible cell is the associative square itself. -/
private def strictProducts : Products M Unit where
  group := h
  Pairing X Y Z := X ⊗ Y ⟶ Z
  hom v := v
  onto v := ⟨v,rfl⟩
  Cell {X Y Z _ _ _} a b c d := PLift
    (a ▷ Z ≫ b = (α_ X Y Z).hom ≫ X ◁ c ≫ d)
  square _ _ _ _ := ⟨fun ⟨v⟩ => v.down,fun e => ⟨⟨e⟩⟩⟩
  act _ x := x
  act_mul _ _ _ := rfl
  act_one _ := rfl
  act_transitive _ _ := ⟨(),Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩

private def tautological : NerveFrame M (strictProducts h) where
  obj X := X
  product a := a

variable (x : MonoidalSimplex M n)

include h in
/-- Each diagonal object is a unit. Both weak unit equations follow
from the associativity squares, so imposing the existence of units
leaves the nerve unchanged. -/
theorem exists_unit :
    ∃ e : ∀ i : Fin (n+1), x.edge (le_refl i) ≅ 𝟙_ M,
      ∀ {i j : Fin (n+1)} (p : i ≤ j),
        x.triangle le_rfl p = unitEdgeLeft (e i) _ ∧
          x.triangle p le_rfl = unitEdgeRight (e j) _ :=
  ⟨((tautological h).frame x).unitIso,fun p =>
    ⟨((tautological h).frame x).cls_eq_unitEdgeLeft p (x.square le_rfl le_rfl p),
     ((tautological h).frame x).cls_eq_unitEdgeRight p (x.square p le_rfl le_rfl)⟩⟩

end CatLib.MonoidalSimplex
