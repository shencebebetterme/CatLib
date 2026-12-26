/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:40:14 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.Modular.HopfLinkCharacters
import CatLib.QuantumTopology.CenterFactorization

/-! # The factorization functor into the Drinfeld center

The two sections associated to the braiding and its reverse give a bifunctor
on the underlying linear categories. Its Deligne extension is an equivalence
when the Müger center is trivial. See EGNO, Proposition 8.20.12.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- The Hom comparison in R507 on arbitrary objects and in all universes. -/
theorem pairFunctor_homEquiv (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C) (hm : r.IsModular k) (X X' Y Y' : C) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
      ((pairFunctor C).obj (X,Y) ⟶ (pairFunctor C).obj (X',Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = (pairFunctor C).map (Prod.mkHom f g) :=
  (QuantumTopology.centerProduct k r hm).exists_homEquiv X X' Y Y'

/-- For the ordinary opposite category, use the dual of the second
input and the mate of each morphism in the opposite direction. -/
theorem pairFunctor_dual_homEquiv (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C) (hm : r.IsModular k) (X X' Y Y' : C) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y' ⟶ Y)) ≃ₗ[k]
      ((pairFunctor C).obj (X,Yᘁ) ⟶ (pairFunctor C).obj (X',Y'ᘁ)),
      ∀ (f : X ⟶ X') (g : Y' ⟶ Y), e (f ⊗ₜ[k] g) = (pairFunctor C).map (Prod.mkHom f (gᘁ)) :=
  QuantumTopology.centerDualHom k r hm X X' Y Y'

universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

/-- The same bilinear functor used in the finite tensor category criterion. -/
abbrev pairBilinear : RightExactBilinearFunctor k C C (Center C) := centralPairBilinear k C

variable [IsAlgClosed k] {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C C P) (nd : IsMugerNondegenerate C)

/-- R507 identifies the universal extension of the two lifts for any modular category. -/
theorem isEquivalence_pairLift_of_modular (r : RibbonStructure C) (hm : r.IsModular k) :
    (T.lift (pairBilinear k)).obj.IsEquivalence :=
  QuantumTopology.deligneLift T (pairBilinear k)
    (DeligneTensorProduct.labelEquiv k C) (DeligneTensorProduct.labelEquiv k C)
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (QuantumTopology.centerProduct k r hm)

include nd in
/-- Trivial Müger center suffices without a pivotal structure in arbitrary characteristic. -/
theorem isEquivalence_pairLift : (T.lift (pairBilinear k)).obj.IsEquivalence :=
  factorizable_of_trivialMuger k C T nd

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
