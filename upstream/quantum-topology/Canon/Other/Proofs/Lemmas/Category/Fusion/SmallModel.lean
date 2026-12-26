/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.PositiveDimensions
public import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
public import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
public import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image
public import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
public import Canon.Other.Proofs.Lemmas.Category.Ribbon.Pullback
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
/-! # Small models of ribbon fusion categories -/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe u v v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D]

attribute [local instance] Mat_.linear

omit [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  [RigidCategory D] [BraidedCategory D] [RibbonCategory D] [IsFusionCategory ℂ D] in
/-- Formal direct sums in a category with finite biproducts are the category itself. -/
theorem Mat_.embedding_isEquivalence : (Mat_.embedding D).IsEquivalence := by
  have := Abelian.hasFiniteBiproducts (C := D)
  have : (Mat_.embedding D).EssSurj := ⟨fun M => ⟨⨁ M.X,
    ⟨(Mat_.embedding D).mapBiproduct M.X ≪≫ (Mat_.isoBiproductEmbedding M).symm⟩⟩⟩
  exact { }

/-- An equivalence with the small model of graded spaces moves a ribbon fusion category there,
with modularity and positive dimensions. The model comes back by a braided functor whose
comparisons have every property of the unit of the equivalence. -/
theorem exists_smallModel_of_equivalence {m n : ℕ} {s : Fin m → D} {i₀ : Fin m}
    (hs : IsSplittingFamily ℂ s) (ei : s i₀ ≅ 𝟙_ D)
    (e : @CategoryTheory.Equivalence D (GradedVect.SmallModel.{u} ℂ (Fin n)) _
      GradedVect.SmallModel.category.{u, v, 0})
    [e.inverse.Additive] [e.inverse.Linear ℂ] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P) (_ : MonoidalCategory P)
      (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P) (_ : RigidCategory P)
      (_ : IsFusionCategory ℂ P) (_ : BraidedCategory P) (_ : RibbonCategory P)
      (E : D ⥤ P) (_ : E.Braided) (_ : E.Additive) (_ : E.Linear ℂ),
      E.IsEquivalence ∧ (IsModularCategory ℂ D → IsModularCategory ℂ P) ∧
        (HasPositiveDimensions D → HasPositiveDimensions P) ∧
        ∃ (G : P ⥤ D) (_ : G.Braided) (_ : G.Full) (_ : G.Faithful) (_ : G.Additive)
          (_ : G.Linear ℂ), ∀ Pr : ∀ {A B : D}, (A ≅ B) → Prop, (∀ Z, Pr (e.unitIso.app Z)) →
            (∀ X Y, Pr (Functor.Monoidal.μIso G X Y)) ∧ Pr (Functor.Monoidal.εIso G) := by
  classical
  let P := Monoidal.Transported e
  let _ : Preadditive P := GradedVect.SmallModel.preadditive.{u, v, 0}
  let _ : Abelian P := GradedVect.SmallModel.abelian.{u, v, 0}
  let _ : Linear ℂ P := GradedVect.SmallModel.linear.{u, v, 0}
  let G : P ⥤ D := (Monoidal.equivalenceTransported e).inverse
  let _ : G.Braided := (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  have : G.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.IsEquivalence)
  have : G.Additive := inferInstanceAs e.inverse.Additive
  have : G.Linear ℂ := inferInstanceAs (e.inverse.Linear ℂ)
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
  let _ : RibbonCategory P := RibbonCategory.pullback G
  -- the members split the model
  have hu : IsSplittingFamily ℂ fun x : Fin m => E.obj (s x) := hs.map_of_isEquivalence E
  have : IsFusionCategory ℂ P :=
    { isSemisimpleObject := fun X => by
        have := Abelian.hasFiniteBiproducts (C := P)
        obtain ⟨r, idx, b, ⟨hb⟩, hpt⟩ := hu.exists_fin_bicone X
        exact ⟨r, _, fun a => hu.simple (idx a), b, ⟨hb⟩, ⟨eqToIso hpt.symm⟩⟩
      finiteDimensional_hom := fun X Y =>
        Module.Finite.equiv (M := (G.obj X ⟶ G.obj Y))
          (LinearEquiv.ofBijective (G.mapLinearMap ℂ) ⟨G.map_injective, G.map_surjective⟩).symm
      finite_simpleClass := by
        refine Finite.of_surjective
          (fun x => have := hu.simple x; SimpleClass.mk (E.obj (s x))) fun c => ?_
        obtain ⟨X, hX, rfl⟩ := SimpleClass.mk_surjective c
        obtain ⟨x, ⟨i⟩⟩ := hu.exists_iso_of_simple X
        have := hu.simple x
        exact ⟨x, SimpleClass.mk_eq_mk_iff.2 ⟨i.symm⟩⟩
      finrank_end_unit := by
        let i : 𝟙_ P ≅ E.obj (s i₀) := Functor.Monoidal.εIso E ≪≫ E.mapIso ei.symm
        rw [HomFinrank.finrank_hom_congr i i]
        exact hu.finrank_end_eq_one i₀ }
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, fun hD => ?_, fun hD X hX => ?_, G, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun Pr hPr => ⟨fun X Y => hPr _, hPr _⟩⟩
  · have : Finite (SimpleClass P) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
    have : Finite (SimpleClass D) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
    refine { isUnit_sMatrix := fun {_} => (isUnit_sMatrix_iff ℂ).2 ⟨sphericalDim_ne_zero, ?_⟩ }
    have ht := hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ hD.isUnit_sMatrix
    have := simple_unit ℂ (C := D)
    refine hasTrivialMuegerCentre_of_simple fun X _ hc => ?_
    have : Simple (G.obj X) := simple_obj G X
    have hGX : muegerCentre D (G.obj X) := muegerCentre_iff.2 fun Y =>
      (((muegerCentre_iff.1 hc) (G.objPreimage Y)).map G).of_iso_right
        (G.objObjPreimageIso Y)
    obtain ⟨i⟩ := hasTrivialMuegerCentre_iff_simple.1 ht (G.obj X) inferInstance hGX
    exact ⟨G.preimageIso (i ≪≫ Functor.Monoidal.εIso G)⟩
  · have : Simple (G.obj X) := simple_obj G X
    obtain ⟨r, hr, he⟩ := hD (G.obj X) inferInstance
    refine ⟨r, hr, G.map_injective ?_⟩
    rw [← cancel_epi (ε G), ← cancel_mono (η G), Category.assoc,
      (RibbonCategory.isRibbonFunctor_pullback G).map_catDim X, he]
    erw [G.map_smul, G.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Functor.Monoidal.ε_η]

omit [BraidedCategory D] [RibbonCategory D] in
/-- A fusion category is linearly equivalent to a small model of graded spaces. -/
theorem exists_smallModel_functor :
    ∃ (n : ℕ) (T : @Functor (GradedVect.SmallModel.{u} ℂ (Fin n))
        GradedVect.SmallModel.category.{u, v, 0} D _),
      T.IsEquivalence ∧ ∃ (_ : T.Additive), T.Linear ℂ := by
  obtain ⟨n, s, i₀, hs, -⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ D
  have := Abelian.hasFiniteBiproducts (C := D)
  let Φ : GradedVect ℂ (Fin n) ⥤ Mat_ D := gradedLines s
  have : Φ.IsEquivalence := gradedLines_isEquivalence hs
  have : (Mat_.embedding D).IsEquivalence := Mat_.embedding_isEquivalence
  have : (Mat_.embedding D).Linear ℂ := ⟨fun f r => rfl⟩
  let M : Mat_ D ⥤ D := (Mat_.embedding D).inv
  have : M.Additive := @Equivalence.inverse_additive _ _ _ _ _ _ (Mat_.embedding D).asEquivalence
    (inferInstanceAs (Mat_.embedding D).Additive)
  have : M.Linear ℂ := @Equivalence.inverseLinear _ _ _ _ _ _ _ _ _ _
    (Mat_.embedding D).asEquivalence (inferInstanceAs ((Mat_.embedding D).Linear ℂ))
  let T : GradedVect.SmallModel.{u} ℂ (Fin n) ⥤ D :=
    GradedVect.SmallModel.toGradedVect.{u, 0, v} ℂ (Fin n) ⋙ Φ ⋙ M
  have : T.IsEquivalence := inferInstanceAs
    (GradedVect.SmallModel.toGradedVect.{u, 0, v} ℂ (Fin n) ⋙ Φ ⋙ M).IsEquivalence
  exact ⟨n, T, inferInstance, inferInstanceAs
    (GradedVect.SmallModel.toGradedVect.{u, 0, v} ℂ (Fin n) ⋙ Φ ⋙ M).Additive, inferInstanceAs
    ((GradedVect.SmallModel.toGradedVect.{u, 0, v} ℂ (Fin n) ⋙ Φ ⋙ M).Linear ℂ)⟩

end Canon
