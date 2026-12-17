/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:22:54 +08:00
-/
import CatLib.TensorCategory.Module.RegularDeligneInduction

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open CatLib CatLib.InternalHochschild
open scoped MonoidalLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor

universe u v
variable {k : Type u} [Field k]
  {C : Type (max (v+1) u)} [Category.{v} C] [FiniteMultitensorCategory k C]
  {E : Type*} [Category.{v} E] [FiniteMultitensorCategory k E]
  (T : DeligneTensorProduct.{v,max (v+1) u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

example :
    letI := deligneAction T
    IsExactModuleAction E C := by
  let := deligneAction T
  let := deligneLinearModule T
  exact RegularEnvelopingAction.exactAction T (deligneRegularEnvelopingAction T)

example :
    letI := deligneAction T
    letI := deligneLinearModule T
    ∃ e : DualModuleCategory E C k ≌ Center C, Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  let := deligneAction T
  let := deligneLinearModule T
  exact ⟨centerEquivalence T,
    ⟨centerEquivalence_monoidal T⟩,
    centerEquivalence_linear T⟩

noncomputable example {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) {A : E} :
    letI := deligneAction T
    ModuleInternalHom E (𝟙_ C) (𝟙_ C) A →
      ((I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C)) :=
  deligneInductionUnitIso T adj

#print axioms RegularEnvelopingAction.dualBimoduleEquivalence
#print axioms RegularEnvelopingAction.dualCenterEquivalence
#print axioms deligneRegularEnvelopingAction
#print axioms deligneLinearModule
#print axioms centerEquivalence
#print axioms centerEquivalence_linear
#print axioms centerEquivalence_monoidal
#print axioms deligneInductionUnitIso
