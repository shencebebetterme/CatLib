/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:40:14 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import CatLib.CategoryTheory.Monoidal.BraidedProduct
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # The factorization functor into the Drinfeld center

The two sections associated to the braiding and its reverse give a bifunctor
on the underlying linear categories. Its Deligne extension is an equivalence
when the Müger center is trivial. See EGNO, Proposition 8.20.12.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter

/-- Multiply the positive central lift of the first input by the reverse lift of the second. -/
abbrev pairFunctor (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    C × C ⥤ Center C :=
  (Center.ofBraided C).prod (reverseBraided (A := C)) ⋙ tensor (Center C)

section Braiding
variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Use the given braiding on the first factor and the reversed braiding on the second. -/
@[instance_reducible] def pairSourceBraiding : BraidedCategory (C × C) :=
  @productBraiding C C _ _ _ _ _ (reverseBraiding C)

attribute [local instance] pairSourceBraiding

set_option backward.isDefEq.respectTransparency false in
/-- The tensorator of the factorization bifunctor intertwines the two specified braidings. -/
@[instance_reducible] def pairFunctorBraided : (pairFunctor C).Braided where
  toMonoidal := inferInstance
  braided X Y := by
    let F := Center.ofBraided C
    let G := reverseBraided (A := C)
    have h : (β_ (G.obj Y.2) (F.obj X.1)).hom = (β_ (F.obj X.1) (G.obj Y.2)).inv := by
      apply (cancel_mono (β_ (F.obj X.1) (G.obj Y.2)).hom).mp
      rw [Iso.inv_hom_id]
      apply Center.ext
      change (β_ X.1 Y.2).inv ≫ (β_ X.1 Y.2).hom = 𝟙 _
      exact Iso.inv_hom_id _
    have eq := congrArg Center.Hom.f (tensorμ_braiding_of_centralizes (F.obj X.1) (G.obj X.2)
      (F.obj Y.1) (G.obj Y.2) h)
    apply Center.ext
    change (((tensorμ (F.obj X.1) (G.obj X.2) (F.obj Y.1) (G.obj Y.2)).f ≫
      (𝟙 _ ⊗ₘ 𝟙 _)) ≫ ((β_ X.1 Y.1).hom ⊗ₘ (β_ Y.2 X.2).inv)) = _ ≫
      ((tensorμ (F.obj Y.1) (G.obj Y.2) (F.obj X.1) (G.obj X.2)).f ≫ (𝟙 _ ⊗ₘ 𝟙 _))
    simp only [id_tensorHom_id]
    erw [Category.comp_id, Category.comp_id]
    exact eq

end Braiding

universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

/-- The two lifts and tensor multiplication give a separately right-exact bilinear functor. -/
def pairBilinear : RightExactBilinearFunctor k C C (Center C) := by
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  refine ⟨pairFunctor C, ?_, ?_⟩
  · intro Y
    let F := Prod.sectL C Y ⋙ pairFunctor C
    let : F.Additive := ⟨by
      intro X Z f g
      apply Center.ext
      change (f+g) ⊗ₘ 𝟙 Y = (f ⊗ₘ 𝟙 Y) + (g ⊗ₘ 𝟙 Y)
      simp⟩
    let : F.Linear k := ⟨by
      intro X Z f a
      apply Center.ext
      change (a • f) ⊗ₘ 𝟙 Y = a • (f ⊗ₘ 𝟙 Y)
      simp⟩
    exact ⟨(exact_of_all_projective F).2, inferInstanceAs (F.Linear k)⟩
  · intro X
    let F := Prod.sectR X C ⋙ pairFunctor C
    let : F.Additive := ⟨by
      intro Y Z f g
      apply Center.ext
      change 𝟙 X ⊗ₘ (f+g) = (𝟙 X ⊗ₘ f) + (𝟙 X ⊗ₘ g)
      simp⟩
    let : F.Linear k := ⟨by
      intro Y Z f a
      apply Center.ext
      change 𝟙 X ⊗ₘ (a • f) = a • (𝟙 X ⊗ₘ f)
      simp⟩
    exact ⟨(exact_of_all_projective F).2, inferInstanceAs (F.Linear k)⟩

variable [IsAlgClosed k] [CharZero k] {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C C P) (nd : IsMugerNondegenerate C)

include nd in
/-- On a nondegenerate braided fusion category the canonical Deligne extension is an equivalence. -/
theorem isEquivalence_pairLift : (T.lift (pairBilinear k)).obj.IsEquivalence := by
  let := fusionCategory_center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let c := DeligneTensorProduct.labelEquiv k C
  exact T.isEquivalence_lift_of_simplePairs (pairBilinear k) c c
    (split_of_isAlgClosed C k) (split_of_isAlgClosed C k) (split_of_isAlgClosed (Center C) k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) ((c.prodCongr c).trans (Nondegenerate.braidedPairEquiv k nd))
    (fun i j => (Nondegenerate.braidedPairLabelRepIso (K := k) nd (c i) (c j)).symm)

/-- The equivalence of underlying categories induced by the two central sections. -/
def deligneFactorization : P ≌ Center C :=
  letI := isEquivalence_pairLift k T nd
  (T.lift (pairBilinear k)).obj.asEquivalence

/-- Restriction of the equivalence to exterior products recovers the original bifunctor. -/
def deligneFactorizationIso :
    T.tensor.obj ⋙ (deligneFactorization k T nd).functor ≅ pairFunctor C :=
  T.liftIso (pairBilinear k)

/-- The Deligne model with the braided tensor structure transported along its canonical extension. -/
abbrev FactorizationProduct := Monoidal.Transported (deligneFactorization k T nd).symm

/-- Braided equivalence from the Deligne product to the center. The exterior
functor below identifies its two input braidings, including the reversal. -/
abbrev braidedDeligneFactorization : FactorizationProduct k T nd ≌ Center C :=
  (Monoidal.equivalenceTransported (deligneFactorization k T nd).symm).symm

instance : (braidedDeligneFactorization k T nd).functor.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (deligneFactorization k T nd).symm).inverse.Braided

instance : (braidedDeligneFactorization k T nd).inverse.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (deligneFactorization k T nd).symm).functor.Braided

/-- The original exterior tensor functor, viewed in the transported braided category. -/
abbrev factorizationExterior : C × C ⥤ FactorizationProduct k T nd := T.tensor.obj

/-- Multiplying the two sections and then applying the inverse equivalence agrees with
the original exterior functor on objects and morphisms. -/
def pairInverseIsoExterior :
    pairFunctor C ⋙ (braidedDeligneFactorization k T nd).inverse ≅ factorizationExterior k T nd :=
  Functor.isoWhiskerRight (deligneFactorizationIso k T nd).symm _ ≪≫
    Functor.isoWhiskerLeft T.tensor.obj (deligneFactorization k T nd).unitIso.symm

attribute [local instance] pairSourceBraiding pairFunctorBraided

/-- The actual exterior product is strong braided for the componentwise tensor
and the original and reverse braidings. Its tensorator is transported through
the displayed natural identification with the paired lifts. -/
@[instance_reducible] def factorizationExteriorBraided : (factorizationExterior k T nd).Braided := by
  let i := pairInverseIsoExterior k T nd
  let := Functor.Monoidal.transport i
  let := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let h := Functor.LaxBraided.ofNatIso i
  exact { braided := h.braided }

end CatLib.FusionCenter
