/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.PositiveDimensions
public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import CatLib.Models.GradedVec.Finite.Mat
public import CatLib.Models.GradedVec.Finite.SmallModel
public import CatLib.Modular.MuegerCriterion
public import CatLib.Modular.SplitFamily
public import CatLib.TensorCategory.MatCompletion.Properties
public import CatLib.Modular.Integrality
public import CatLib.TensorCategory.Ribbon.Balanced.FunctorDim
public import CatLib.TensorCategory.Ribbon.Balanced.Pullback
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

@[expose] public section
open CatLib
/-! # Small models of ribbon fusion categories -/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CatLib.FusionCategory

universe u v w v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [RigidCategory D] [BraidedCategory D]
  [RibbonStructure D] [IsFusionCategory ℂ D]

/-- Transport a ribbon fusion category along a linear equivalence. Modularity and
positive dimensions pass to the model. Any property of the components of the unit
also holds for the unit and tensor comparisons of the inverse functor. -/
theorem exists_smallModel_of_equivalence {A : Type u} [Category.{v} A] [Abelian A]
    [Linear ℂ A] (e : D ≌ A)
    [e.inverse.Additive] [e.inverse.Linear ℂ] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P) (_ : MonoidalCategory P)
      (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P) (_ : RigidCategory P)
      (_ : IsFusionCategory ℂ P) (_ : BraidedCategory P) (_ : RibbonStructure P)
      (E : D ⥤ P) (_ : E.Braided) (_ : E.Additive) (_ : E.Linear ℂ),
      E.IsEquivalence ∧ (IsModularCategory ℂ D → IsModularCategory ℂ P) ∧
        (HasPositiveDimensions D → HasPositiveDimensions P) ∧
        ∃ (G : P ⥤ D) (_ : G.Braided) (_ : G.Full) (_ : G.Faithful) (_ : G.Additive)
          (_ : G.Linear ℂ), ∀ Pr : ∀ {A B : D}, (A ≅ B) → Prop, (∀ Z, Pr (e.unitIso.app Z)) →
            (∀ X Y, Pr (Functor.Monoidal.μIso G X Y)) ∧ Pr (Functor.Monoidal.εIso G) := by
  classical
  let P := Monoidal.Transported e
  let _ : Preadditive P := (inferInstance : Preadditive A)
  let _ : Abelian P := (inferInstance : Abelian A)
  let _ : Linear ℂ P := (inferInstance : Linear ℂ A)
  let G : P ⥤ D := (Monoidal.equivalenceTransported e).inverse
  let _ : G.Braided := (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  have : G.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.IsEquivalence)
  have : G.Additive := ‹e.inverse.Additive›
  have : G.Linear ℂ := ‹e.inverse.Linear ℂ›
  let _ : MonoidalPreadditive P := monoidalPreadditive_of_faithful G
  have : MonoidalLinear ℂ P := MonoidalLinear.ofFaithful ℂ G
  let E : D ⥤ P := (Monoidal.equivalenceTransported e).functor
  let _ : E.Braided := (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)
  have : E.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.IsEquivalence)
  have : E.Additive := @Equivalence.inverse_additive _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Additive›
  have : E.Linear ℂ := @Equivalence.inverseLinear _ _ _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Linear ℂ›
  let _ : RigidCategory P :=
    rigidCategoryOfEquivalence (Monoidal.equivalenceTransported e).symm.toAdjunction
  let _ : RibbonStructure P := RibbonStructure.pullback inferInstance G
  have : G.asEquivalence.functor.Additive := ‹G.Additive›
  have : G.asEquivalence.functor.Linear ℂ := ‹G.Linear ℂ›
  let : G.asEquivalence.functor.Monoidal := (inferInstance : G.Monoidal)
  have : IsFusionCategory ℂ P := IsFusionCategory.ofMonoidalEquivalence ℂ G.asEquivalence
  have := IsMultifusionCategory.schur ℂ (C := P)
  have := IsMultifusionCategory.schur ℂ (C := D)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, fun hD => ?_, fun hD X hX => ?_, G, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun Pr hPr => ⟨fun X Y => hPr _, hPr _⟩⟩
  · have : Finite (SimpleClass P) := FiniteAbelianCategory.finite_simples (k := ℂ)
    have : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := ℂ)
    refine { isUnit_sMatrix := fun {_} => (isUnit_sMatrix_iff ℂ).2 ⟨sphericalDim_ne_zero, ?_⟩ }
    have ht := hasTrivialMugerCenter_of_isUnit_sMatrix ℂ hD.isUnit_sMatrix
    have := RingCategory.simpleUnit ℂ (C := D)
    refine hasTrivialMugerCenter_of_simple fun X _ hc => ?_
    have : Simple (G.obj X) := simple_obj G X
    have hGX : mugerCenter D (G.obj X) := mugerCenter_iff.2 fun Y =>
      (((mugerCenter_iff.1 hc) (G.objPreimage Y)).map G).of_iso_right
        (G.objObjPreimageIso Y)
    obtain ⟨i⟩ := hasTrivialMugerCenter_iff_simple.1 ht (G.obj X) inferInstance hGX
    exact ⟨G.preimageIso (i ≪≫ Functor.Monoidal.εIso G)⟩
  · have : Simple (G.obj X) := simple_obj G X
    obtain ⟨r, hr, he⟩ := hD (G.obj X) inferInstance
    refine ⟨r, hr, G.map_injective ?_⟩
    rw [← cancel_epi (ε G), ← cancel_mono (η G), Category.assoc,
      (ChosenRibbon.isRibbonFunctor_pullback G).map_catDim X, he]
    erw [G.map_smul, G.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Functor.Monoidal.ε_η]

/-- A fusion category over an algebraically closed field is linearly equivalent
to the small model of finite graded spaces. -/
theorem exists_smallModel_functor {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [RigidCategory D] [IsFusionCategory k D] :
    ∃ (n : ℕ) (T : @Functor (GradedVect.SmallModel.{u} k (Fin n))
        GradedVect.SmallModel.category.{u, v, w} D _),
      T.IsEquivalence ∧ ∃ (_ : T.Additive), T.Linear k := by
  obtain ⟨n, s, _, hs, -⟩ := IsFusionCategory.exists_fin_splittingFamily k D
  have := Abelian.hasFiniteBiproducts (C := D)
  have := gradedLines_isEquivalence hs
  have := TensorCategory.isEquivalence_embedding D
  let e := (Mat_.embedding D).asEquivalence
  have : e.functor.Additive := inferInstanceAs (Mat_.embedding D).Additive
  have : e.functor.Linear k := inferInstanceAs ((Mat_.embedding D).Linear k)
  let T := GradedVect.SmallModel.toGradedVect.{u, w, v} k (Fin n) ⋙
    gradedLines s ⋙ e.inverse
  exact ⟨n, T, inferInstance, inferInstanceAs T.Additive, inferInstanceAs (T.Linear k)⟩

end CatLib.FusionCategory
