/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.UnitaryEquivalence
/-
Monoidal equivalences of C*-fusion categories are monoidally isomorphic to unitary ones, and
two C*-fusion categories with linearly monoidally equivalent underlying categories are
unitarily monoidally equivalent.
-/
public import CatLib.FusionCategory.Unitarity.Lifting.Equivalence
public import CatLib.TensorCategory.UnitaryIso

@[expose] public section
open CatLib
/-!
# Monoidal equivalences of C*-fusion categories

* `CatLib.TensorCategory.exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence`: a `ℂ`-linear monoidal
  equivalence of C*-fusion categories is isomorphic, by a monoidal natural isomorphism, to a
  `ℂ`-linear monoidal equivalence that is unitary;
* `CatLib.TensorCategory.exists_isUnitaryMonoidalFunctor_of_equivalence_of_equivalence`: two C*-fusion
  categories whose underlying categories receive `ℂ`-linear monoidal equivalences from the
  same category are unitarily monoidally equivalent;
* `CatLib.TensorCategory.exists_braided_iso_isUnitaryMonoidalFunctor_of_isEquivalence`: the braided form of
  the first result.

* `CatLib.TensorCategory.isUnitaryMonoidalEquivalence_of_isEquivalence`: a unitary monoidal functor that is an
  equivalence is a unitary monoidal equivalence, every object being unitarily isomorphic to a
  value.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [AdmitsFusion ℂ D] [DaggerCategory D] [DaggerLinear D] [IsUnitaryFusion D]

/-- A `ℂ`-linear monoidal equivalence of C*-fusion categories is isomorphic, by a monoidal
natural isomorphism, to a `ℂ`-linear monoidal equivalence that is a unitary monoidal functor. -/
theorem exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (_ : G.IsEquivalence) (_ : G.Additive) (_ : G.Linear ℂ)
      (i : F ≅ G), NatTrans.IsMonoidal i.hom ∧ CatLib.Unitary.IsUnitary G := by
  obtain ⟨w₁, w₂, h⟩ := exists_isUnitaryMonoidalFunctor_conjFunctor_conjFunctor F
  let i : F ≅ conjFunctor (conjFunctor F w₁) w₂ :=
    conjFunctorIso F w₁ ≪≫ conjFunctorIso (conjFunctor F w₁) w₂
  have hadd : (conjFunctor (conjFunctor F w₁) w₂).Additive := Functor.additive_of_iso i
  refine ⟨_, inferInstance, Functor.isEquivalence_of_iso i, hadd, Functor.linear_of_iso ℂ i,
    i, ?_, h⟩
  change NatTrans.IsMonoidal ((conjFunctorIso F w₁).hom ≫
    (conjFunctorIso (conjFunctor F w₁) w₂).hom)
  infer_instance

/-- Two C*-fusion categories with `ℂ`-linear monoidal equivalences from one category `E` are
related by a unitary monoidal equivalence, which is `ℂ`-linear. -/
theorem exists_isUnitaryMonoidalFunctor_of_equivalence_of_equivalence {E : Type u₀}
    [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    (F₁ : E ⥤ C) [F₁.Monoidal] [F₁.Additive] [F₁.Linear ℂ] [F₁.IsEquivalence]
    (F₂ : E ⥤ D) [F₂.Monoidal] [F₂.Additive] [F₂.Linear ℂ] [F₂.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (_ : G.IsEquivalence) (_ : G.Additive) (_ : G.Linear ℂ),
      CatLib.Unitary.IsUnitary G := by
  let e : E ≌ C := F₁.asEquivalence
  have : e.functor.Monoidal := ‹F₁.Monoidal›
  have : e.functor.Additive := ‹F₁.Additive›
  have : e.functor.Linear ℂ := ‹F₁.Linear ℂ›
  let _ := e.inverseMonoidal
  obtain ⟨G, hGm, hGe, hGa, hGl, -, -, hG⟩ :=
    exists_iso_isUnitaryMonoidalFunctor_of_isEquivalence (e.inverse ⋙ F₂)
  exact ⟨G, hGm, hGe, hGa, hGl, hG⟩

/-- A `ℂ`-linear braided monoidal equivalence of braided C*-fusion categories is isomorphic, by
a monoidal natural isomorphism, to a `ℂ`-linear braided monoidal equivalence that is a unitary
monoidal functor. -/
theorem exists_braided_iso_isUnitaryMonoidalFunctor_of_isEquivalence [BraidedCategory C]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (_ : G.IsEquivalence) (_ : G.Additive) (_ : G.Linear ℂ)
      (i : F ≅ G), NatTrans.IsMonoidal i.hom ∧ CatLib.Unitary.IsUnitary G := by
  obtain ⟨G, hGb, i, hi, hG⟩ := exists_braided_iso_isUnitaryMonoidalFunctor F
  have hadd : G.Additive := Functor.additive_of_iso i
  exact ⟨G, hGb, Functor.isEquivalence_of_iso i, hadd, Functor.linear_of_iso ℂ i, i, hi, hG⟩

end CatLib.TensorCategory
