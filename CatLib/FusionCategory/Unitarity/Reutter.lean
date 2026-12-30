/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:27:58 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.TensorCategory.UnitaryEquivalence
public import CatLib.FusionCategory.Unitarity.TensorFunctors
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.TensorCategory.BraidedAutoequivalence
import CatLib.FusionCategory.Unitarity.Linear.Uniqueness.Theorems
import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Reutter's unitary lifts in fusion categories (R731, R732, R734)

The output records essential surjectivity by unitary isomorphisms. For
a braided equivalence the comparison to the specified functor is retained
so that it can be whiskered by a marking of a fusion subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory
attribute [local instance] AdmitsFusion.ofExisting TensorCategory.IsUnitaryFusion.ofExisting
  TensorCategory.IsUnitaryBraidedFusion.ofExisting
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]

variable [UnitaryFusionCategory C] [UnitaryFusionCategory D]

/-- R731. Replace a given tensor equivalence, with the natural comparison. -/
theorem replace_equivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G ∧ UnitaryEssSurj G := by
  obtain ⟨G,m,i,a,l,c,u⟩ := replace_tensor F
  let := Functor.isEquivalence_of_iso i
  exact ⟨G,m,i,inferInstance,a,l,c,u,unitaryEssSurj G⟩

/-- R732. The common underlying fusion category requires no dagger. -/
theorem unique_over {A : Type*} [Category* A] [FusionCategory ℂ A]
    (F : A ⥤ C) (T : A ⥤ D) [F.Monoidal] [T.Monoidal] [F.IsEquivalence] [T.IsEquivalence]
    [F.Additive] [T.Additive] [F.Linear ℂ] [T.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧ IsUnitary G ∧ UnitaryEssSurj G := by
  have hf : CatLib.TensorCategory.IsTensorEquivalent ℂ A C :=
    ⟨F, inferInstance, IsFaithfulExactLinear.of_isEquivalence F, inferInstance⟩
  have ht : CatLib.TensorCategory.IsTensorEquivalent ℂ A D :=
    ⟨T, inferInstance, IsFaithfulExactLinear.of_isEquivalence T, inferInstance⟩
  obtain ⟨G,m,h⟩ := CatLib.TensorCategory.exists_isUnitaryMonoidalEquivalence_of_isTensorEquivalent_proved hf ht
  obtain ⟨a,l,e,u,s⟩ := h
  exact ⟨G,m,e,a,l,u,s⟩

variable [BraidedCategory C] [BraidedCategory D]

/-- R734. Neither source nor target needs a separate assumption on the
dagger of the braiding. -/
theorem replace_braided (F : C ⥤ D) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G ∧ UnitaryEssSurj G := by
  obtain ⟨G,m,i,a,l,c,u⟩ := replace_braided_tensor F
  let := Functor.isEquivalence_of_iso i
  exact ⟨G,m,i,inferInstance,a,l,c,u,unitaryEssSurj G⟩

/-- A lift on the bundled braided equivalence, ready to compose with
embeddings of the base category. -/
theorem replace_braided_equivalence (E : LinearBraidedEquivalence ℂ C D) :
    ∃ T : LinearBraidedEquivalence ℂ C D, ∃ i : E.equiv.functor ≅ T.equiv.functor,
      i.hom.IsMonoidal ∧ IsUnitary T.equiv.functor ∧ UnitaryEssSurj T.equiv.functor := by
  obtain ⟨G,b,i,_,a,l,c,u,s⟩ := replace_braided E.equiv.functor
  exact ⟨{ equiv := G.asEquivalence, braided := b, additive := a, linear := l },i,c,u,s⟩

end CatLib.Unitary
