/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:17:05 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleCarrier
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TwoCategory.Modules.Unitary.Forget

/-! # Biequivalence between unitary and algebraic module categories

The ordinary module bicategory and its locally C*-enriched counterpart
use the very same object universe for their module categories. No
indecomposability hypothesis or nonzero assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryModCat
open CategoryTheory MonoidalCategory Unitary.Modules
open scoped Bicategory
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {C : Type t} [Category.{v} C] [UFC C]

/-- Regard the source of a presentation as an object of the unitary bicategory. -/
def ofPresentation {M : ModCat.{v,u} ℂ C} (P : Presentation.{u} C M) :
    UnitaryModCat.{v,u} C where
  base := P.model
  cstar := P.cstar
  action := P.daggerAction

/-- The underlying comparison is precisely the module equivalence of the presentation. -/
def comparison {M : ModCat.{v,u} ℂ C} (P : Presentation.{u} C M) :
    Bicategory.Equivalence ((forget C).obj (ofPresentation P)) M :=
  ModCat.ofModuleEquivalence (M := P.model) (N := M) P.comparison

/-- A choice retaining the original object type. -/
def presentation (M : ModCat.{v,u} ℂ C) : Presentation.{u} C M :=
  Classical.choose (Presentation.exists_same_carrier C M.semisimple)

theorem presentation_carrier (M : ModCat.{v,u} ℂ C) :
    (presentation M).model.carrier = M.carrier :=
  Classical.choose_spec (Presentation.exists_same_carrier C M.semisimple)

variable (C)

/-- Forgetting adjoints and unitarity is a locally complex-linear biequivalence. -/
instance forget_isBiequivalence : IsBiequivalence (forget.{v,u} C).toPseudofunctor where
  onHom M N := mapFunctor_isEquivalence M N
  onObjects M := ⟨ofPresentation (presentation M),⟨comparison (presentation M)⟩⟩

end CatLib.TwoCategory.UnitaryModCat
