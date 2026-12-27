/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralCrossing
public import CatLib.FusionCategory.Grading.PicardPositiveCharge

/-! # Central inclusions supplied by Picard sectors

The positive bimodule models trivialize the difference between the outer
actions. This gives neutral crossings, including the two hexagons, already
on a system of multiplications. For the system of an actual grading these
are the homogeneous tests for a central inclusion of its neutral component.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction Classical
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
universe u
variable {k H : Type u} [Field k] [Group H] {C : Type (u+1)} [Category.{u} C]

namespace PicardMultiplication
variable [FusionCategory k C] (P : PicardMultiplication k H C)

/-- A central identification of the left and right actions in every degree. -/
structure NeutralCharge where
  iso (g : H) (X : C) (m : (P.piece g).carrier) : X ⊙ₗ m ≅ m ⊙ᵣ X
  natural (g : H) (X : C) {m n : (P.piece g).carrier} (f : m ⟶ n) :
    X ⊴ₗ f ≫ (iso g X n).hom = (iso g X m).hom ≫ f ⊵ᵣ X
  charge (g : H) {X Y : C} (f : X ⟶ Y) (m : (P.piece g).carrier) :
    f ⊵ₗ m ≫ (iso g Y m).hom = (iso g X m).hom ≫ m ⊴ᵣ f
  pair (g h : H) (X : C) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (iso (g*h) X ((P.product g h).tensor.obj.toFunctor.obj (m,n))).hom ≫ ((P.product g h).outer.rightIso m n X).hom =
      ((P.product g h).outer.leftIso X m n).hom ≫ (P.product g h).tensor.obj.contract X (iso g X m).hom (iso h X n).hom
  tensor (g : H) (X Y : C) (m : (P.piece g).carrier) :
    (iso g (X ⊗ Y) m).hom ≫ (αₗ (mop Y) (mop X) m).hom =
      (αₗ X Y m).hom ≫ X ⊴ₗ (iso g Y m).hom ≫
        μₗ (MonoidalRightAction.actionRight ((P.piece g).carrier) Y) X m ≫ (iso g X m).hom ⊵ᵣ Y

/-- Positivity fixes the crossing on the neutral sector, including its orientation. -/
def NeutralCharge.Positive [BraidedCategory C] {P : PicardMultiplication k H C} (b : P.NeutralCharge) :
    Prop := ∀ g X Y m,
    (b.iso g X (Y ⊙ₗ m)).hom =
      (centralActionIso ((Center.ofBraided C).obj X) Y m).hom ≫
        Y ⊴ₗ (b.iso g X m).hom ≫ μₗ (MonoidalRightAction.actionRight (P.piece g).carrier X) Y m

end PicardMultiplication

namespace PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k] [CharZero k] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    (ι : H →* G)

theorem restrictedTensor_isModuleProduct (g h : H) :
    IsModuleProduct.{u,u+1} (restrictedTensor nd F ι g h) := by
  suffices ∀ {a b c : G} (e : c = a*b),
      IsModuleProduct.{u,u+1} (sectorTensorTo.{u,u+1} nd F e) from this (map_mul ι g h)
  rintro a b _ rfl
  exact sectorTensor_isModuleProduct.{u,u+1} nd F a b

variable {nd F ι} {P : PicardMultiplication k H C}

/-- Recover the central charge from positive models of all sectors.
No reassociations or nondegeneracy assumption enter this construction. -/
def chargeOfProducts (M : H → PicardModule k C)
    (T : ∀ g h, BimoduleTensorProduct.{u,u+1} k C C C
      (M g).fusionBimodule.carrier (M h).fusionBimodule.carrier (M (g*h)).fusionBimodule.carrier)
    (v : ∀ g h, IsModuleProduct.{u,u+1} (T g h))
    (J : ∀ g, BimoduleCategoryEquivalence C C (P.piece g).carrier (M g).fusionBimodule.carrier)
    (t : ∀ g h, (P.product g h).IsProductMap (T g h) (J g) (J h) (J (g*h))) :
    P.NeutralCharge where
  iso g := through.{u,u+1} (J g)
  natural g X _ _ f := through_naturality.{u,u+1} (J g) X f
  charge g _ _ f m := through_charge.{u,u+1} (J g) f m
  pair g h := through_pair.{u,u+1} (J g) (J h) (J (g*h)) (l := (P.product g h).outer)
      (r := (T g h).outer) ⟨(t g h).choose,(t g h).choose_spec⟩
      (v g h)
  tensor g := through_tensor.{u,u+1} (J g)

/-- The neutral charge obtained from fixed identifications of all sectors. -/
def normalizedCharge
    (J : ∀ g, BimoduleCategoryEquivalence C C (P.piece g).carrier
      (F.obj (Discrete.mk (ι g))).fusionBimodule.carrier)
    (t : ∀ g h, (P.product g h).IsProductMap (restrictedTensor nd F ι g h)
      (J g) (J h) (J (g*h))) : P.NeutralCharge :=
  chargeOfProducts (fun g => F.obj (Discrete.mk (ι g))) (restrictedTensor nd F ι)
    (restrictedTensor_isModuleProduct nd F ι) J t

/-- The two hexagons hold before any reassociation is chosen. -/
theorem IsSectorMultiplication.positiveCharge (s : IsSectorMultiplication nd F ι P) :
    ∃ b : P.NeutralCharge, b.Positive := by
  obtain ⟨J,t⟩ := s
  exact ⟨normalizedCharge J t, fun g => through_action.{u,u+1} (J g)⟩

theorem IsSectorMultiplication.neutralCharge (s : IsSectorMultiplication nd F ι P) :
    Nonempty P.NeutralCharge := ⟨s.positiveCharge.choose⟩

end PicardModule

namespace FusionGrading
variable [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C H) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory

/-- The bimodule lineator identities on the ordinary multiplication
are precisely the two homogeneous hexagons. -/
def crossingOfCharge (b : (γ.picardMultiplication hf).NeutralCharge) : γ.NeutralCrossing where
  iso X {g} {_} m := (γ.component k C g).ι.mapIso (b.iso g X ⟨_,m⟩)
  natural X {g} {_ _} m n f := congrArg (γ.component k C g).ι.map
    (b.natural g X (m := ⟨_,m⟩) (n := ⟨_,n⟩) ((γ.component k C g).homMk f))
  charge {_ _} f {g} {_} m := congrArg (γ.component k C g).ι.map (b.charge g f ⟨_,m⟩)
  pair X {g h} {M N} m n := by
    apply Iso.ext
    apply (cancel_mono (α_ M N X.obj).hom).mp
    have a := congrArg (γ.component k C (g*h)).ι.map (b.pair g h X ⟨_,m⟩ ⟨_,n⟩)
    simp only [RelativeHalfBraiding.crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [← tensorHom_id,← id_tensorHom M]
    exact a
  tensor X Y {g} {M} m := by
    apply Iso.ext
    apply (cancel_mono (α_ M X.obj Y.obj).inv).mp
    simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    exact congrArg (γ.component k C g).ι.map (b.tensor g X Y ⟨_,m⟩)

end FusionGrading
end CatLib
