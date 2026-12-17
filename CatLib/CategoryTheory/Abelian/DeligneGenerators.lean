/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:31:27 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BalancedTensorFunctor
public import CatLib.CategoryTheory.Abelian.BilinearGeneratorExtension

/-! # The Deligne property from a pair of projective generators

Suppose the exterior object of a pair of projective generators is again a
projective generator, with the expected tensor product of endomorphisms.
Any right exact bilinear functor then gives a linear action of this last
endomorphism algebra. Tensoring with this action gives the desired extension.
Evaluation at the generating pair also detects and extends transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits RightExactBilinearFunctor
open scoped CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C D E A : Type*}
    [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} A]
    [Abelian C] [Abelian D] [Abelian E] [Abelian A]
    [Linear k C] [Linear k D] [Linear k E] [Linear k A]
    (J : RightExactBilinearFunctor k C D E) (P : C) (Q : D)
    (bij : Function.Bijective (J.mapTensor P P Q Q))


section Action
variable (F : RightExactBilinearFunctor k C D A)

/-- Comparison of the two canonical maps on endomorphisms of the generator. -/
def comparisonMap : ((J.obj.obj (P,Q)) ⟶ (J.obj.obj (P,Q))) →ₗ[k] (F.obj.obj (P,Q) ⟶ F.obj.obj (P,Q)) :=
  (F.mapTensor P P Q Q).comp (LinearEquiv.ofBijective _ bij).symm.toLinearMap

@[simp] theorem comparisonMap_apply (z : (P ⟶ P) ⊗[k] (Q ⟶ Q)) :
    comparisonMap J P Q bij F (J.mapTensor P P Q Q z) = F.mapTensor P P Q Q z := by
  let e := LinearEquiv.ofBijective _ bij
  exact congrArg (F.mapTensor P P Q Q) (e.symm_apply_apply z)

theorem comparisonMap_pair (x : P ⟶ P) (y : Q ⟶ Q) :
    comparisonMap J P Q bij F (J.obj.map (x ×ₘ y)) = F.obj.map (x ×ₘ y) := by
  simpa using comparisonMap_apply J P Q bij F (x ⊗ₜ[k] y)

include bij in
/-- Composition in the target corresponds to composition in both factors. -/
theorem comparisonMap_comp (a b : (J.obj.obj (P,Q)) ⟶ (J.obj.obj (P,Q))) :
    comparisonMap J P Q bij F (a ≫ b) = comparisonMap J P Q bij F a ≫ comparisonMap J P Q bij F b := by
  obtain ⟨z,rfl⟩ := bij.surjective a
  obtain ⟨w,rfl⟩ := bij.surjective b
  induction z with
  | add z t hz ht => rw [map_add, Preadditive.add_comp, map_add, hz, ht, map_add, Preadditive.add_comp]
  | tmul f g =>
    induction w with
    | add w t hw ht => rw [map_add, Preadditive.comp_add, map_add, hw, ht, map_add, Preadditive.comp_add]
    | tmul x y =>
      simp only [mapTensor_tmul, comparisonMap_pair, ← Functor.map_comp]
      exact comparisonMap_pair J P Q bij F (f ≫ x) (g ≫ y)

/-- The value of the bifunctor at the generating pair is a module over the
endomorphisms of the exterior object. -/
def exteriorAction : LinearEndAction k (J.obj.obj (P,Q)) (F.obj.obj (P,Q)) where
  map := comparisonMap J P Q bij F
  map_id := by
    have h := comparisonMap_pair J P Q bij F (𝟙 P) (𝟙 Q)
    rwa [show 𝟙 P ×ₘ 𝟙 Q = 𝟙 (P,Q) from rfl, J.obj.map_id, F.obj.map_id] at h
  map_comp := comparisonMap_comp J P Q bij F

end Action

section Generators
variable [Projective P] [Projective Q] [Projective (J.obj.obj (P,Q))]
    (p : GeneratesByFiniteSums P) (q : GeneratesByFiniteSums Q) (s : GeneratesByFiniteSums (J.obj.obj (P,Q)))

include p q in
/-- A compatible isomorphism at the generating pair extends to a natural isomorphism. -/
theorem iso_of_generator_pair {F G : RightExactBilinearFunctor k C D A}
    (e : F.obj.obj (P,Q) ≅ G.obj.obj (P,Q))
    (h : ∀ (x : P ⟶ P) (y : Q ⟶ Q),
      F.obj.map (x ×ₘ y) ≫ e.hom = e.hom ≫ G.obj.map (x ×ₘ y)) :
    Nonempty (F ≅ G) := by
  obtain ⟨α,hα,_⟩ := existsUnique_natTrans_on_pair p q (F := F) (G := G) e.hom h
  have g (x : P ⟶ P) (y : Q ⟶ Q) :
      G.obj.map (x ×ₘ y) ≫ e.inv = e.inv ≫ F.obj.map (x ×ₘ y) := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← h, Category.assoc, e.hom_inv_id, e.hom_inv_id_assoc, Category.comp_id]
  obtain ⟨β,hβ,_⟩ := existsUnique_natTrans_on_pair p q (F := G) (G := F) e.inv g
  refine ⟨ObjectProperty.isoMk _ ⟨α,β,?_,?_⟩⟩
  · apply natTrans_ext_on_pair p q (F := F) (G := F)
    simp [hα,hβ]
  · apply natTrans_ext_on_pair p q (F := G) (G := G)
    simp [hα,hβ]

include p q bij in
/-- Every right exact bilinear functor has a right exact linear extension. -/
theorem essSurj_of_generators [LocallyFinite k E] (A : Type*) [Category.{v} A]
    [Abelian A] [Linear k A] : (deligneRestriction k A J).EssSurj := by
  constructor
  intro F
  let ρ := exteriorAction J P Q bij F
  let H : RightExactLinearFunctor k E A :=
    ⟨ρ.tensorFunctor, ρ.preservesFiniteColimits,
      inferInstanceAs (ρ.tensorFunctor.Linear k)⟩
  refine ⟨H, ?_⟩
  suffices Nonempty (F ≅ (deligneRestriction k A J).obj H) from this.map Iso.symm
  apply iso_of_generator_pair P Q p q (F := F) (G := (deligneRestriction k A J).obj H)
    ρ.coefficientIso
  intro x y
  have h := ρ.coefficientIso_hom_naturality (J.obj.map (x ×ₘ y))
  change comparisonMap J P Q bij F _ ≫ _ = _ at h
  rw [comparisonMap_pair] at h
  exact h

omit [Projective P] [Projective Q] in
include p q s bij in
/-- Restriction along the exterior product is fully faithful. -/
theorem bijective_of_generators (F G : RightExactLinearFunctor k E A) :
    Function.Bijective ((deligneRestriction k A J).map : (F ⟶ G) → _) := by
  let R := deligneRestriction k A J
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  let : PreservesFiniteColimits F.obj := F.property.1
  constructor
  · intro α β h
    apply ObjectProperty.hom_ext
    apply TensorPresentation.natTrans_ext (J.obj.obj (P,Q)) s
    exact congrArg (fun η : R.obj F ⟶ R.obj G => η.hom.app (P,Q)) h
  · intro α
    let a : F.obj.obj (J.obj.obj (P,Q)) ⟶ G.obj.obj (J.obj.obj (P,Q)) := α.hom.app (P,Q)
    have comm (u : (J.obj.obj (P,Q)) ⟶ (J.obj.obj (P,Q))) : F.obj.map u ≫ a = a ≫ G.obj.map u := by
      obtain ⟨z,rfl⟩ := bij.surjective u
      induction z with
      | tmul x y =>
        rw [mapTensor_tmul]
        exact α.hom.naturality (x ×ₘ y)
      | add z t hz ht =>
        rw [map_add, Functor.map_add, Functor.map_add, Preadditive.add_comp, hz, ht,
          Preadditive.comp_add]
    obtain ⟨β,hβ,_⟩ := TensorPresentation.existsUnique_natTrans (J.obj.obj (P,Q))
      (F := F.obj) (G := G.obj) s a comm
    refine ⟨ObjectProperty.homMk β, ObjectProperty.hom_ext _ ?_⟩
    exact natTrans_ext_on_pair p q (F := R.obj F) (G := R.obj G) hβ

end Generators

variable [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]

/-- A projective generator in each factor and their exterior projective generator
suffice for the full Deligne universal property when their endomorphisms match. -/
theorem universal_of_projective_generators [Projective P] [Projective Q] [Projective (J.obj.obj (P,Q))]
    (p : IsSeparator P) (q : IsSeparator Q) (s : IsSeparator (J.obj.obj (P,Q)))
    (bij : Function.Bijective (J.mapTensor P P Q Q))
    (A : Type*) [Category.{v} A] [Abelian A] [Linear k A] :
    (deligneRestriction k A J).IsEquivalence := by
  have gp : GeneratesByFiniteSums P := fun X =>
    ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X p⟩
  have gq : GeneratesByFiniteSums Q := fun X =>
    ⟨_,_,FiniteRightAdjoint.epi_basisDesc k Q X q⟩
  have gs : GeneratesByFiniteSums (J.obj.obj (P,Q)) := fun X =>
    ⟨_,_,FiniteRightAdjoint.epi_basisDesc k (J.obj.obj (P,Q)) X s⟩
  exact { faithful := ⟨fun h => (bijective_of_generators J P Q bij gp gq gs _ _).1 h⟩
          full := ⟨(bijective_of_generators J P Q bij gp gq gs _ _).2⟩
          essSurj := essSurj_of_generators J P Q bij gp gq A }

end CatLib.DeligneTensorProduct
