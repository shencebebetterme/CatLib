/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:05:35 +08:00
-/
module

public import CatLib.TensorCategory.Extension.ModulePentagon

/-! # The fourth obstruction from lifted module-functor pentagons

A module presentation of each pentagon determines `O₄` without a choice of
scalar witnesses. Changing the module presentations leaves the result unchanged,
since all their edges evaluate to the same reassociation maps.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.MonoidalCategory
namespace GradedStructure.ModulePresentation
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {B : Type*} [Category* B] [MonoidalCategory B]
  [MonoidalLeftAction B C] (P : D.ModulePresentation B)

/-- The scalar ratio of the two paths on each quadruple of components. -/
def defect : G → G → G → G → kˣ := P.exists_defect.choose

/-- The scalar ratio controls the pentagon on every tuple of actual objects. -/
theorem hasDefect : D.HasDefect P.defect := P.exists_defect.choose_spec

/-- The fourth obstruction determined by the lifted module functors. -/
def obstruction₄ : groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  P.hasDefect.obstruction₄

/-- Independence of the common module categories and of every evaluation chart. -/
theorem obstruction₄_eq {B' : Type*} [Category* B'] [MonoidalCategory B']
    [MonoidalLeftAction B' C] (Q : D.ModulePresentation B') :
    P.obstruction₄ = Q.obstruction₄ :=
  (P.hasDefect.cocycle.cohomologyClass_eq_iff Q.hasDefect.cocycle).mpr
    ⟨1, fun a b c d => by simp [P.hasDefect.unique Q.hasDefect, fourCoboundary]⟩

/-- The pentagons admit a common scalar correction iff the class in `H⁴` vanishes. -/
theorem obstruction₄_eq_zero_iff :
    P.obstruction₄ = 0 ↔ Nonempty D.Correction := by
  rw [obstruction₄, P.hasDefect.obstruction₄_eq_zero_iff]
  exact ⟨fun ⟨j,hj⟩ => ⟨⟨j,hj⟩⟩, fun ⟨j⟩ => ⟨j.val,j.property⟩⟩

include P in
/-- After fixing a correction, the ratio map onto `H³` is surjective and
identifies precisely corrections intertwined by a scalar tensorator. -/
theorem classification (j : D.Correction) :
    ∃ p : D.Correction → groupCohomology (trivialAssociatorCoefficients G kˣ) 3,
      Function.Surjective p ∧ ∀ l r, p l = p r ↔ ∃ q, D.Intertwines l.val r.val q :=
  ⟨P.hasDefect.coordinate j, P.hasDefect.coordinate_surjective j, P.hasDefect.coordinate_eq_iff j⟩

end GradedStructure.ModulePresentation
end CatLib.TensorReassociation
