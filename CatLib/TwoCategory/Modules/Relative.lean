/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:18:11 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndUniqueness

public import CatLib.TensorCategory.Module.RelativeUniqueness

public import CatLib.TwoCategory.Modules.Relative.EndGenerator

public import CatLib.TensorCategory.Module.ActionProbe
public import CatLib.TensorCategory.Module.RelativeMiddleGenerator

public import CatLib.TwoCategory.Modules.Relative.EndOuterMonoidal
public import CatLib.TensorCategory.Module.FiniteBimoduleGenerator

public import CatLib.TwoCategory.Modules.Relative.EndBalanced

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact

public import CatLib.FusionCategory.Morita.RelativeProductNonzero

public import CatLib.TwoCategory.Monoidal
public import CatLib.TwoCategory.Modules.Relative.AssociatorCoherence
public import CatLib.TwoCategory.Modules.Relative.UnitCoherence
public import CatLib.TwoCategory.Modules.Relative.PentagonNaturality
public import CatLib.TwoCategory.Modules.Relative.TriangleNaturality
public import CatLib.TwoCategory.Modules.Relative.UnitPentagonCoherence
public import CatLib.TwoCategory.Modules.Relative.UnitorComparison
public import CatLib.TwoCategory.Modules.Relative.FreeEmbedding
public import CatLib.TwoCategory.Modules.Relative.RegularSplit

/-! # The monoidal 2-category of bimodules over a fusion category

`Bimodules.monoidal k C` packages the entire structure.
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

/-- The four modifications over the chosen pseudonatural equivalences. -/
def cells : MonoidalCells (Bimodules k C) where
  tensor := tensor k C
  unit := unit k C
  associator := associator k C
  leftUnitor := leftUnitor k C
  rightUnitor := rightUnitor k C
  assocEquiv M N P := M.relativeAssociator N P
  leftEquiv M := M.relativeLeftUnitor
  rightEquiv M := M.relativeRightUnitor
  assoc_hom _ _ _ := rfl
  left_hom _ := rfl
  right_hom _ := rfl
  pentagon M N P Q := M.relativePentagonator N P Q
  leftTriangle M N := M.relativeLeftTriangle N
  triangle M N := M.relativeTriangle N
  rightTriangle M N := M.relativeRightTriangle N

set_option maxHeartbeats 1600000 in
/-- Each of the four 2-isomorphisms is natural in all its arguments. -/
theorem naturality : (cells k C).Naturality where
  pentagon f g h l := relativePentagonator_naturality f g h l
  triangle f g := relativeTriangle_naturality f g
  leftTriangle f g := relativeLeftTriangle_naturality f g
  rightTriangle f g := relativeRightTriangle_naturality f g

set_option maxHeartbeats 1600000 in
/-- The monoidal 2-category of finite semisimple bimodule categories,
with tensor product over `C` and the regular bimodule as unit. -/
def monoidal : MonoidalBicategory (Bimodules k C) where
  cells := cells k C
  naturality := naturality k C
  pentagonCoherence M N P Q R := M.relativePentagonCoherence N P Q R
  secondUnit M N P := M.relativeSecondUnitCoherence N P
  thirdUnit M N P := M.relativeThirdUnitCoherence N P

end Bimodules
end CatLib.TwoCategory
