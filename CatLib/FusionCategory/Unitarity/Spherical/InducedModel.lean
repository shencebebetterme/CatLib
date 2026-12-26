/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Unitarity.Spherical
public import CatLib.Modular.Integrality
public import CatLib.Modular.MuegerCriterion
public import CatLib.TensorCategory.Ribbon.Balanced.Pullback
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section
open CatLib
/-! # Unitary models on enlarged objects -/

open CategoryTheory MonoidalCategory Limits ComplexConjugate Functor.Monoidal

noncomputable section

namespace CatLib.FusionCategory

universe w v u v' u'

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonStructure D]

/-- The category induced along a surjection on isomorphism classes is a modular model, unitary
for an involution on its morphisms that respects the comparisons. -/
theorem exists_inducedModel_isUnitary (hD : IsModularCategory ℂ D) {O : Type w} (π : O → D)
    (hπ : ∀ X : D, ∃ p, Nonempty (π p ≅ X)) (one : O) (ε : 𝟙_ D ≅ π one) (mul : O → O → O)
    (μ : ∀ p q, π p ⊗ π q ≅ π (mul p q))
    (dag : ∀ p q, (π p ⟶ π q) → (π q ⟶ π p))
    (hcomp : ∀ p q r (f : π p ⟶ π q) (g : π q ⟶ π r),
      dag p r (f ≫ g) = dag q r g ≫ dag p q f)
    (hinv : ∀ p q (f : π p ⟶ π q), dag q p (dag p q f) = f)
    (hadd : ∀ p q (f g : π p ⟶ π q), dag p q (f + g) = dag p q f + dag p q g)
    (hsmul : ∀ p q (z : ℂ) (f : π p ⟶ π q), dag p q (z • f) = conj z • dag p q f)
    (hpos : ∀ p q (f : π p ⟶ π q), dag p q f ≫ f = 0 → f = 0)
    (htensor : ∀ p q p' q' (f : π p ⟶ π q) (g : π p' ⟶ π q'),
      dag (mul p p') (mul q q') ((μ p p').inv ≫ (f ⊗ₘ g) ≫ (μ q q').hom) =
        (μ q q').inv ≫ (dag p q f ⊗ₘ dag p' q' g) ≫ (μ p p').hom)
    (hassoc : ∀ p q r,
      dag _ _ ((μ (mul p q) r).inv ≫ (μ p q).inv ▷ π r ≫ (α_ (π p) (π q) (π r)).hom ≫
          π p ◁ (μ q r).hom ≫ (μ p (mul q r)).hom) =
        (μ p (mul q r)).inv ≫ π p ◁ (μ q r).inv ≫ (α_ (π p) (π q) (π r)).inv ≫
          (μ p q).hom ▷ π r ≫ (μ (mul p q) r).hom)
    (hleft : ∀ p, dag _ p ((μ one p).inv ≫ ε.inv ▷ π p ≫ (λ_ (π p)).hom) =
      (λ_ (π p)).inv ≫ ε.hom ▷ π p ≫ (μ one p).hom)
    (hright : ∀ p, dag _ p ((μ p one).inv ≫ π p ◁ ε.inv ≫ (ρ_ (π p)).hom) =
      (ρ_ (π p)).inv ≫ π p ◁ ε.hom ≫ (μ p one).hom)
    (hbraid : ∀ p q, dag _ _ ((μ p q).inv ≫ (β_ (π p) (π q)).hom ≫ (μ q p).hom) =
      (μ q p).inv ≫ (β_ (π p) (π q)).inv ≫ (μ p q).hom) :
    ∃ (C : Type w) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonStructure C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)) (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive)
      (_ : F.Linear ℂ),
      F.IsEquivalence ∧ IsRibbonFunctor F ∧ IsUnitary C := by
  classical
  let C := InducedCategory D π
  let F : C ⥤ D := inducedFunctor π
  have : F.EssSurj := ⟨hπ⟩
  have : F.IsEquivalence := { }
  have : F.Additive := { }
  have : F.Linear ℂ := { }
  -- the products
  let _ : MonoidalCategoryStruct C :=
    { tensorObj := mul
      whiskerLeft := fun p {q r} f =>
        InducedCategory.homMk ((μ p q).inv ≫ π p ◁ f.hom ≫ (μ p r).hom)
      whiskerRight := fun {q r} f p =>
        InducedCategory.homMk ((μ q p).inv ≫ f.hom ▷ π p ≫ (μ r p).hom)
      tensorHom := fun {p q p' q'} f g =>
        InducedCategory.homMk ((μ p p').inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μ q q').hom)
      tensorUnit := one
      associator := fun p q r => InducedCategory.isoMk ((μ (mul p q) r).symm ≪≫
        whiskerRightIso (μ p q).symm (π r) ≪≫ α_ (π p) (π q) (π r) ≪≫
        whiskerLeftIso (π p) (μ q r) ≪≫ μ p (mul q r))
      leftUnitor := fun p => InducedCategory.isoMk
        ((μ one p).symm ≪≫ whiskerRightIso ε.symm (π p) ≪≫ λ_ (π p))
      rightUnitor := fun p => InducedCategory.isoMk
        ((μ p one).symm ≪≫ whiskerLeftIso (π p) ε.symm ≪≫ ρ_ (π p)) }
  let data : Monoidal.InducingFunctorData F :=
    { μIso := μ
      εIso := ε
      whiskerLeft_eq := fun _ _ _ _ => rfl
      whiskerRight_eq := fun _ _ => rfl
      tensorHom_eq := fun _ _ => rfl
      associator_eq := fun X Y Z => by
        show (μ (mul X Y) Z).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          id_tensorHom, Category.assoc, whiskerRightIso_hom, whiskerLeftIso_hom]
        rfl
      leftUnitor_eq := fun X => by
        show (μ one X).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          Category.assoc, whiskerRightIso_hom]
        rfl
      rightUnitor_eq := fun X => by
        show (μ X one).inv ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
          Category.assoc, whiskerLeftIso_hom]
        rfl }
  let _ : MonoidalCategory C := Monoidal.induced F data
  let _ : F.Monoidal := Monoidal.fromInducedMonoidal F data
  let _ : MonoidalPreadditive C := monoidalPreadditive_of_faithful F
  have : MonoidalLinear ℂ C := MonoidalLinear.ofFaithful ℂ F
  have : HasFiniteProducts C := ⟨fun n =>
    Adjunction.hasLimitsOfShape_of_equivalence (J := Discrete (Fin n)) F⟩
  let _ : Abelian C := abelianOfEquivalence F
  let _ : F.asEquivalence.functor.Monoidal := (inferInstance : F.Monoidal)
  let _ : RigidCategory C := rigidCategoryOfEquivalence F.asEquivalence.toAdjunction
  let hB : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  let _ : F.Braided :=
    { braided := fun X Y => by
        simp +instances [hB, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let _ : RibbonStructure C := RibbonStructure.pullback inferInstance F
  have hF := ChosenRibbon.isRibbonFunctor_pullback F
  -- modularity
  have : IsFusionCategory ℂ D := hD.toIsFusionCategory
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear ℂ := ‹F.Linear ℂ›
  have : IsFusionCategory ℂ C := IsFusionCategory.ofMonoidalEquivalence ℂ F.asEquivalence
  have : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := ℂ)
  have := IsMultifusionCategory.schur ℂ (C := C)
  have := IsMultifusionCategory.schur ℂ (C := D)
  have := RingCategory.simpleUnit ℂ (C := D)
  have : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  have hM : IsModularCategory ℂ C := by
    refine { isUnit_sMatrix := fun {_} => (isUnit_sMatrix_iff ℂ).2 ⟨sphericalDim_ne_zero, ?_⟩ }
    have ht := hasTrivialMugerCenter_of_isUnit_sMatrix ℂ hD.isUnit_sMatrix
    refine hasTrivialMugerCenter_of_simple fun X _ hc => ?_
    have : Simple (F.obj X) := simple_obj F X
    have hFX : mugerCenter D (F.obj X) := mugerCenter_iff.2 fun Y =>
      (((mugerCenter_iff.1 hc) (F.objPreimage Y)).map F).of_iso_right (F.objObjPreimageIso Y)
    obtain ⟨i⟩ := hasTrivialMugerCenter_iff_simple.1 ht (F.obj X) inferInstance hFX
    exact ⟨F.preimageIso (i ≪≫ Functor.Monoidal.εIso F)⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hM, inferInstance, F,
    inferInstance, inferInstance, inferInstance, inferInstance, hF, ⟨?_⟩⟩
  exact
    { toDaggerCategory := DaggerCategory.ofInvolution
        (fun ⦃X Y⦄ f => InducedCategory.homMk (dag X Y f.hom))
        (fun ⦃_ _ _⦄ f g => InducedCategory.hom_ext (hcomp _ _ _ f.hom g.hom))
        (fun ⦃_ _⦄ f => InducedCategory.hom_ext (hinv _ _ f.hom))
      add := fun f g => InducedCategory.hom_ext (hadd _ _ f.hom g.hom)
      smul := fun z f => InducedCategory.hom_ext (hsmul _ _ z f.hom)
      eq_zero_of_dagger_comp_self := fun f h =>
        InducedCategory.hom_ext (hpos _ _ f.hom (congrArg InducedCategory.Hom.hom h))
      tensor_dagger := fun f g => InducedCategory.hom_ext (htensor _ _ _ _ f.hom g.hom)
      associator_unitary := fun p q r => InducedCategory.hom_ext <| by
        refine (hassoc p q r).trans ?_
        show _ = ((μ (mul p q) r).symm ≪≫ whiskerRightIso (μ p q).symm (π r) ≪≫
          α_ (π p) (π q) (π r) ≪≫ whiskerLeftIso (π p) (μ q r) ≪≫ μ p (mul q r)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerRightIso_inv, whiskerLeftIso_inv,
          Iso.symm_inv]
      leftUnitor_unitary := fun p => InducedCategory.hom_ext <| by
        refine (hleft p).trans ?_
        show _ = ((μ one p).symm ≪≫ whiskerRightIso ε.symm (π p) ≪≫ λ_ (π p)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerRightIso_inv, Iso.symm_inv]
      rightUnitor_unitary := fun p => InducedCategory.hom_ext <| by
        refine (hright p).trans ?_
        show _ = ((μ p one).symm ≪≫ whiskerLeftIso (π p) ε.symm ≪≫ ρ_ (π p)).inv
        simp only [Iso.trans_inv, Category.assoc, whiskerLeftIso_inv, Iso.symm_inv]
      dagger_braiding := fun p q => InducedCategory.hom_ext <| by
        refine Eq.trans (congrArg (dag _ _) (F.map_preimage _))
          (Eq.trans ?_ (F.map_preimage _).symm)
        refine (hbraid p q).trans ?_
        show _ = ((μIso F p q).symm ≪≫ β_ (π p) (π q) ≪≫ μIso F q p).inv
        simp only [Iso.trans_inv, Category.assoc, Iso.symm_inv]
        rfl }

end CatLib.FusionCategory

end
