/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:37:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneCurrying
public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.TensorCategory.Factorizable

/-! # Comparing prescribed factorization functors with the canonical center lift

The two central embeddings yield the same bifunctor in curried and uncurried
form. Thus a right exact linear factorization functor in the sense of R959–960
is isomorphic to the Deligne extension used in CatLib's Müger criterion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Functor MonoidalCategory FusionCenter
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- On a pair, both presentations multiply the positive and negative central lifts. -/
def FusionCenter.curryPairFunctorIso (C : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] : curry.obj (pairFunctor C) ≅ TensorCategory.factorizationBifunctor C :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _) fun {Y Z} f => by
    apply Center.ext
    simp [pairFunctor, TensorCategory.factorizationBifunctor]) fun {X Y} f => by
      ext Z
      simp [pairFunctor, TensorCategory.factorizationBifunctor]

section
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C]
    [MultitensorCategory k C] [BraidedCategory C]
    {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]

/-- The chosen lift supplies a factorization functor for every Deligne model. -/
theorem FusionCenter.centerLift_isFactorizationFunctor
    (S : DeligneTensorProduct.{u,u+1} k C C P) :
    TensorCategory.IsFactorizationFunctor k (curry.obj S.tensor.obj) (centerLift k C S) := by
  obtain ⟨ha, hl, he⟩ := (rightExactLinear_iff k).mp (S.lift (centralPairBilinear k C)).property
  exact ⟨S.isDeligneTensorProduct, ha, hl, he,
    ⟨curry.mapIso (S.liftIso (centralPairBilinear k C)) ≪≫ curryPairFunctorIso C⟩⟩

/-- A factorization functor on the given Deligne square is the center lift,
up to the unique extension of its prescribed comparison on pairs. -/
def TensorCategory.IsFactorizationFunctor.centerLiftIso
    {T : C ⥤ C ⥤ P} {G : P ⥤ Center C} (h : TensorCategory.IsFactorizationFunctor k T G) :
    G ≅ centerLift k C h.isDeligneTensorProduct.uncurryProduct := by
  let S := h.isDeligneTensorProduct.uncurryProduct
  let H : RightExactLinearFunctor k P (Center C) := ⟨G, h.preservesFiniteColimits, h.linear⟩
  apply S.isoOfRestriction H (S.lift (centralPairBilinear k C))
  refine ?_ ≪≫ (S.liftIso (centralPairBilinear k C)).symm
  apply fullyFaithfulCurry.preimageIso
  exact isoWhiskerRight (currying.unitIso.app T).symm ((whiskeringRight C P (Center C)).obj G) ≪≫
    h.nonempty_iso.some ≪≫ (curryPairFunctorIso C).symm

end

namespace TensorCategory.IsFactorizationFunctor
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
    {P : Type (u+1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {T : C ⥤ C ⥤ P} {G : P ⥤ Center C}

/-- The Müger criterion for a supplied factorization functor. The abelian
structure of its domain is part of the Deligne universal property. -/
theorem isEquivalence_iff_muger (h : IsFactorizationFunctor k T G) :
    G.IsEquivalence ↔ IsMugerNondegenerate C := by
  obtain ⟨a, ha⟩ := h.isDeligneTensorProduct.abelian
  subst ha
  exact (Functor.isEquivalence_iff_of_iso h.centerLiftIso).trans
    (isFactorizable_iff_muger_finite k C h.isDeligneTensorProduct.uncurryProduct)

/-- One can test any proposed functor against the canonical lift on any model. -/
theorem isEquivalence_iff_isFactorizable (h : IsFactorizationFunctor k T G)
    {Q : Type (u+1)} [Category.{u} Q] [Abelian Q] [Linear k Q]
    (S : DeligneTensorProduct.{u,u+1} k C C Q) :
    G.IsEquivalence ↔ IsFactorizable k C S :=
  h.isEquivalence_iff_muger.trans (isFactorizable_iff_muger_finite k C S).symm

end TensorCategory.IsFactorizationFunctor
end CatLib
