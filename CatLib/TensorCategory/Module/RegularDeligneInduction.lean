/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:20:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularDeligneAction
public import CatLib.TensorCategory.Center.CanonicalComparison
public import CatLib.TensorCategory.Module.EnvelopingExactAction
public import CatLib.CategoryTheory.Abelian.DeligneTransport

/-! # The induction object at the tensor unit (EGNO 7.16.5(i))

The comparison of regular module and bimodule endofunctors preserves
evaluation at the unit. The reverse internal Hom formula then identifies
the underlying object of the induction of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.Monoidal DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor

universe v l
variable {k : Type l} [Field k]
    {C : Type (max (v+1) l)} [Category.{v} C] [FiniteMultitensorCategory k C]
    {E : Type*} [Category.{v} E] [FiniteMultitensorCategory k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

namespace RegularEnvelopingAction
variable [MonoidalLeftAction E C] [LinearModuleCategory E C k]
    (r : RegularEnvelopingAction T.tensor.obj)

include r in
/-- The regular action satisfies the projective criterion for exactness.
The generator argument takes the Deligne product of the two underlying
linear categories, undoing the tensor reversal on the second factor. -/
theorem exactAction : IsExactModuleAction E C := by
  let : (mopEquiv C).functor.Linear k := by change (mopFunctor C).Linear k; infer_instance
  let e : C ≌ C := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := by change (𝟭 C).Linear k; infer_instance
  let S := T.ofEquivalences e (mopEquiv C)
  refine HopfBimodule.envelopingExactAction S ?_ ?_
  · exact Functor.isoWhiskerLeft ((𝟭 C).prod (mopFunctor C)) r.orbit
  · let L := (𝟭 C).prod (mopFunctor C)
    exact NatIso.ofComponents
      (fun p => μIso T.tensor.obj (L.obj p.1) (L.obj p.2))
      (fun f => Functor.LaxMonoidal.μ_natural T.tensor.obj (L.map f.1) (L.map f.2))

/-- The comparison in Proposition 7.13.8 preserves evaluation at the unit. -/
def evaluationIso :
    (dualBimoduleEquivalence T r).functor ⋙ BimoduleFunctor.evaluateUnit C ≅
      actionRight (DualModuleCategory E C k) (𝟙_ C) :=
  Iso.refl _

/-- Equation (7.53) for any presentation of the regular action. -/
def inductionUnitIso {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
    {A : E} (a : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A) :
    (I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C) :=
  CentralEnd.inductionUnitIso k (exactAction T r) adj a
    (dualBimoduleEquivalence T r) (evaluationIso T r)

end RegularEnvelopingAction

/-- EGNO Proposition 7.16.5(i) for the canonical regular action, with any
choice of right adjoint to the forgetful functor and internal end. -/
def deligneInductionUnitIso
    {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) {A : E} :
    letI := deligneAction T
    ModuleInternalHom E (𝟙_ C) (𝟙_ C) A →
      ((I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C)) :=
  letI := deligneAction T
  letI := deligneLinearModule T
  RegularEnvelopingAction.inductionUnitIso T (deligneRegularEnvelopingAction T) adj

end CatLib.InternalHochschild
