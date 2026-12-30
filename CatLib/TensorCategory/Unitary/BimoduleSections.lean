/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:46:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleSections
public import CatLib.TensorCategory.Unitary.ReverseTensor
public import CatLib.TensorCategory.Unitary.ActionCrossing
public import CatLib.TensorCategory.Unitary.Sections

/-! # The dagger actions and interchange of a unitary exterior product -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Functor.LeftLinear
open BimoduleCategory.Sections
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  DaggerCategory.reverseTensor UnitaryMonoidalCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Right translations have unitary left lineators. -/
def UnitaryInterchange (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [DaggerCategory M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] : Prop :=
  ∀ (X : C) (m : M) (Y : D), IsUnitaryIso (μₗIso (MonoidalRightAction.actionRight M Y) X m)

variable {C D E : Type*} (M : Type*) [Category* C] [Category* D] [Category* E] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E] [DaggerCategory M]
    [UnitaryMonoidalCategory C] [UnitaryMonoidalCategory D]
    [MonoidalLeftAction E M] [DaggerAction E M]

theorem daggerSections {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (u : IsUnitary J) :
    let F := J ⋙ curriedActionMop E M
    letI := left F
    letI := right F
    letI := bimodule F
    DaggerAction C M ∧ DaggerAction Dᴹᵒᵖ M ∧ UnitaryInterchange C D M := by
  let F := J ⋙ curriedActionMop E M
  let := left F
  let := right F
  let := bimodule F
  let := RestrictAction.action J M
  let := DaggerAction.restrict M u
  have r := DaggerAction.restrict M (sectR C Dᴹᵒᵖ)
  refine ⟨DaggerAction.restrict M (sectL C Dᴹᵒᵖ),⟨r.acting,r.acted,r.assoc,r.unit⟩,fun X m Y => ?_⟩
  exact (DaggerAction.crossing u (PairInterchange.sectionSwap_unitary X (mop Y)).symm m).symm

end CatLib.Unitary.Modules
