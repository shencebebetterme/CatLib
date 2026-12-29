/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:28:01 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardNerve
public import CatLib.AlgebraicTopology.CategoricalGroup.FourthInvariant

/-! # Presenting a monoidal nerve by balanced products
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoricalGroup
universe u

abbrev BrauerPicardFrame (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]
    (M : Type*) [Category* M] [MonoidalCategory M] :=
  NerveFrame M (BrauerPicard.products k C)

namespace CategoricalGroup.NerveFrame
open MonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M : Type*} [Category* M] [MonoidalCategory M]
    (P : BrauerPicardFrame k C M) {X Y Z L R T : M}

abbrev piece (X : M) := (P.obj X).val

abbrev pairing (a : X ⊗ Y ⟶ Z) : BrauerPicard.Pairing (P.obj X) (P.obj Y) (P.obj Z) :=
  P.product a

abbrev Filler (a : X ⊗ Y ⟶ L) (b : L ⊗ Z ⟶ T)
    (c : Y ⊗ Z ⟶ R) (d : X ⊗ R ⟶ T) :=
  BrauerPicard.Cell (P.pairing a) (P.pairing b) (P.pairing c) (P.pairing d)

/-- The actual balanced products and comparisons on the edges of a simplex. -/
abbrev Section.diagram {P : BrauerPicardFrame k C M} (s : P.Section)
    {n : ℕ} (x : MonoidalSimplex M n) : BrauerPicard.PreSimplex k C (Fin (n+1)) :=
  BrauerPicard.diagram (s.pre x)

end CategoricalGroup.NerveFrame

end CatLib
