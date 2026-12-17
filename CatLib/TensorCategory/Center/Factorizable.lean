/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:19:10 +08:00
-/
module

public import CatLib.TensorCategory.Center.BraidedDeligneFunctor

/-! # Factorizable braided categories (EGNO 8.6.2)

Factorizability asks whether the canonical tensor functor from the Deligne
product with the reversed braiding is an equivalence. The criterion is
independent of the chosen abelian Deligne model.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C] {P Q : Type*} [Category* P] [Category* Q]
    [Abelian P] [Linear k P] [Abelian Q] [Linear k Q]
    (T : DeligneTensorProduct.{v,max u v} k C C P)
    (S : DeligneTensorProduct.{v,max u v} k C C Q)

/-- EGNO 8.6.2. The canonical extension of the two central embeddings is
an equivalence. Its braided tensor structure is provided by `centerLiftBraided`. -/
def IsFactorizable : Prop := (centerLift k C T).IsEquivalence

/-- Changing the presentation of the exterior product commutes with its
canonical central functor. -/
def centerLiftComparisonIso (L : P ⥤ Q) [L.Linear k] [PreservesFiniteColimits L]
    (e : T.tensor.obj ⋙ L ≅ S.tensor.obj) :
    L ⋙ centerLift k C S ≅ centerLift k C T := by
  let F := S.lift (centralPairBilinear k C)
  let H : RightExactLinearFunctor k P (Center C) := ⟨L ⋙ F.obj,
    rightExactLinear_comp k _ (F := L) (G := F.obj)
      ⟨inferInstanceAs (PreservesFiniteColimits L),inferInstance⟩ F.property⟩
  apply T.isoOfRestriction H (T.lift (centralPairBilinear k C))
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e F.obj ≪≫
    S.liftIso (centralPairBilinear k C) ≪≫ (T.liftIso (centralPairBilinear k C)).symm

/-- Factorizability is invariant under linear equivalence of Deligne
presentations that identifies their exterior functors. -/
theorem isFactorizable_iff_of_equivalence (L : P ≌ Q) [L.functor.Linear k]
    (e : T.tensor.obj ⋙ L.functor ≅ S.tensor.obj) :
    IsFactorizable k C T ↔ IsFactorizable k C S := by
  let i := centerLiftComparisonIso k C T S L.functor e
  constructor
  · intro h
    let := (Functor.isEquivalence_iff_of_iso i).mpr h
    exact Functor.isEquivalence_of_comp_left L.functor (centerLift k C S)
  · intro h
    let : (centerLift k C S).IsEquivalence := h
    exact Functor.isEquivalence_of_iso i

/-- Testing the canonical functor for equivalence can be done with any
linear equivalence that agrees with the pair functor on exterior products.
This is the last identification required by the proof of EGNO 8.6.3. -/
theorem isFactorizable_iff_exists_equivalence :
    IsFactorizable k C T ↔ ∃ L : P ≌ Center C, L.functor.Linear k ∧
      Nonempty (T.tensor.obj ⋙ L.functor ≅ pairFunctor C) := by
  constructor
  · intro h
    let : (centerLift k C T).IsEquivalence := h
    exact ⟨(centerLift k C T).asEquivalence,(T.lift (centralPairBilinear k C)).property.2,
      ⟨T.liftIso (centralPairBilinear k C)⟩⟩
  · rintro ⟨L,hL,⟨i⟩⟩
    let F : RightExactLinearFunctor k P (Center C) := ⟨L.functor,
      inferInstanceAs (PreservesFiniteColimits L.functor),hL⟩
    let t := T.isoOfRestriction F (T.lift (centralPairBilinear k C))
      (i ≪≫ (T.liftIso (centralPairBilinear k C)).symm)
    exact Functor.isEquivalence_of_iso (F := L.functor) t

section Comparison
variable {P' Q' : Type (max u v)} [Category.{v} P'] [Category.{v} Q']
    [Abelian P'] [Abelian Q'] [Linear k P'] [Linear k Q']
    (T' : DeligneTensorProduct.{v,max u v} k C C P')
    (S' : DeligneTensorProduct.{v,max u v} k C C Q')

/-- EGNO 1.11.2 supplies the comparison equivalence for any two Deligne
models in the target universes of the universal property. -/
theorem isFactorizable_iff : IsFactorizable k C T' ↔ IsFactorizable k C S' := by
  let : (T'.comparison S').functor.Linear k := (T'.lift S'.tensor).property.2
  exact isFactorizable_iff_of_equivalence k C T' S' (T'.comparison S') (T'.comparisonTensorIso S')
end Comparison

end CatLib.FusionCenter
