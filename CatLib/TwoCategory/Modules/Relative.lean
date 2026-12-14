module

public import CatLib.TwoCategory.Modules.Relative.AssociatorCoherence
public import CatLib.TwoCategory.Modules.Relative.UnitCoherence
public import CatLib.TwoCategory.Modules.Relative.PentagonNaturality
public import CatLib.TwoCategory.Modules.Relative.TriangleNaturality
public import CatLib.TwoCategory.Modules.Relative.UnitPentagonCoherence
public import CatLib.TwoCategory.Modules.Relative.UnitorComparison
public import CatLib.TwoCategory.Modules.Relative.FreeEmbedding
public import CatLib.TwoCategory.Modules.Relative.RegularSplit

/-! # The monoidal 2-category of bimodules over a fusion category

Composition is strict. The relative Deligne tensor is a pseudofunctor, with
the regular bimodule as unit. The associator and unitors are pseudonatural
transformations equipped componentwise with chosen adjoint equivalences.

The higher cells and laws live in `FiniteSemisimpleBimoduleCategory`.
* `relativePentagonator`, `relativeLeftTriangle`, `relativeTriangle` and
  `relativeRightTriangle` are invertible. Their `_naturality` equations
  are the modification laws.
* `relativePentagonCoherence` is the five-object law.
  `relativeSecondUnitCoherence` and `relativeThirdUnitCoherence` are
  the two mixed unit laws (Schommer-Pries, Appendix C, SM1 and SM2).
* `relativeUnitorComparison` compares the two unitors at the regular
  bimodule. Both double-unit coherences are proved as well.

The more general products of composable bimodules, their universal
properties and their actions on functors are available from the same import.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory FiniteSemisimpleBimoduleCategory
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

/-- Finite semisimple self-bimodules with right exact linear bimodule functors
and bimodule transformations. -/
abbrev Bimodules := FiniteSemisimpleBimoduleCategory.{u+1,u} k C C

namespace Bimodules

/-- The relative Deligne tensor over `C` in both variables. -/
abbrev tensor : Bimodules k C × Bimodules k C ⥤ᵖ Bimodules k C :=
  relativeTensorFunctor k C C C

/-- The regular bimodule. -/
abbrev unit : Bimodules k C := regular k C

/-- The associator between the two iterated tensor pseudofunctors. -/
abbrev associator := associatorTrans k C

/-- The left unit constraint. -/
abbrev leftUnitor := leftUnitorTrans k C C

/-- The right unit constraint. -/
abbrev rightUnitor := rightUnitorTrans k C C

end Bimodules
end CatLib.TwoCategory
