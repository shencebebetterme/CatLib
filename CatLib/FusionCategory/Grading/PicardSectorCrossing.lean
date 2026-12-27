/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorSection
public import CatLib.TensorCategory.Module.CentralProductSquares

/-! # Crossings through the relative product of two Picard sectors

A commutative diagram of center transports gives a square of actual
crossings on the universal balanced pairing. For the negative section
the left edge is the tensorator of the given braided action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace BimoduleTensorProduct.Realizes
variable {k : Type u} [Field k] {C D E : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {T : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v : F ⋙ G ≅ H}
local notation "B" => T.tensor.obj

/-- Specialize the crossing of a relative product to any diagram on the
centers. The middle change of object is absorbed by the balancing. -/
theorem section_product (r : T.Realizes e d f v)
    {Z Z' : Center C} {Y : Center D} {W : Center E}
    (i : Z ⟶ Z') (a : F.obj Z ⟶ Y) (b : G.obj Y ⟶ W) (c : H.obj Z' ⟶ W)
    (h : v.hom.app Z ≫ H.map i ≫ c = G.map a ≫ b)
    (m : M.carrier) (n : N.carrier) :
    i.f ⊵ₗ (B).toFunctor.obj (m,n) ≫ (f.iso Z' ((B).toFunctor.obj (m,n))).hom ≫
      (B).toFunctor.obj (m,n) ⊴ᵣ c.f ≫ (T.outer.rightIso m n W.1).hom =
    (T.outer.leftIso Z.1 m n).hom ≫ (B).contract Y.1
      ((e.iso Z m).hom ≫ m ⊴ᵣ a.f) ((d.iso Y n).hom ≫ n ⊴ᵣ b.f) := by
  let := T.outer.rightLinear m
  let x := (B).toFunctor.obj (m,n)
  have l : i.f ⊵ₗ x ≫ (f.iso Z' x).hom = (f.iso Z x).hom ≫ x ⊴ᵣ (H.map i).f :=
    f.naturality_center i x
  have q : x ⊴ᵣ (G.map a ≫ b).f ≫ (T.outer.rightIso m n W.1).hom =
      (T.outer.rightIso m n (G.obj (F.obj Z)).1).hom ≫ ((B).second m).map (n ⊴ᵣ (G.map a ≫ b).f) :=
    μᵣ_naturality_right ((B).second m) n (G.map a ≫ b).f
  have p : a.f ⊵ₗ n ≫ (d.iso Y n).hom = (d.iso (F.obj Z) n).hom ≫ n ⊴ᵣ (G.map a).f :=
    d.naturality_center a n
  rw [reassoc_of% l, ← r Z m n, Category.assoc, ← actionHomRight_comp_assoc,
    ← actionHomRight_comp_assoc, ← Center.comp_f, ← Center.comp_f, Category.assoc _ _ c, h, q,
    T.outer.centralIso_right_assoc, BalancedBifunctor.contract_second,
    (B).contract_dinatural, reassoc_of% p, ← actionHomRight_comp, Center.comp_f]
  rfl

end BimoduleTensorProduct.Realizes

namespace PicardModule
open FusionCenter BraidedAut
variable {k : Type u} [Field k]
    {C : Type z} [Category.{u} C] [BraidedFusionCategory k C]
    (M : PicardModule k C) {A : C ⥤ C}
local notation "R" => reverseBraided (A := C)
variable (s : A ⋙ reverseBraided (A := C) ⋙ M.centralTransport ≅ reverseBraided (A := C))

/-- Move the image of a charge across one sector. The inverse is the
identification of the right action with the left action twisted by A. -/
def boundaryCrossing (X : C) (m : M.fusionBimodule.carrier) : A.obj X ⊙ₗ m ≅ m ⊙ᵣ X :=
  M.translation.iso ((R).obj (A.obj X)) m ≪≫
    (actionLeft C m).mapIso ((Center.forget C).mapIso (s.app X))

theorem boundaryCrossing_hom (X : C) (m : M.fusionBimodule.carrier) :
    (M.boundaryCrossing s X m).hom =
      (M.translation.iso ((R).obj (A.obj X)) m).hom ≫ m ⊴ᵣ (s.hom.app X).f := rfl

/-- Naturality in the charge. -/
@[reassoc] theorem boundaryCrossing_charge {X Y : C} (f : X ⟶ Y) (m : M.fusionBimodule.carrier) :
    A.map f ⊵ₗ m ≫ (M.boundaryCrossing s Y m).hom =
      (M.boundaryCrossing s X m).hom ≫ m ⊴ᵣ f := by
  have e : M.centralTransport.map ((R).map (A.map f)) ≫ s.hom.app Y =
      s.hom.app X ≫ (R).map f := s.hom.naturality f
  have h : A.map f ⊵ₗ m ≫ (M.translation.iso ((R).obj (A.obj Y)) m).hom =
      (M.translation.iso ((R).obj (A.obj X)) m).hom ≫
        m ⊴ᵣ (M.centralTransport.map ((R).map (A.map f))).f :=
    M.translation.naturality_center ((R).map (A.map f)) m
  rw [boundaryCrossing_hom,boundaryCrossing_hom,reassoc_of% h,Category.assoc,
    ← actionHomRight_comp,← actionHomRight_comp,← Center.comp_f,e]
  rfl

/-- Naturality in the sector object. -/
@[reassoc] theorem boundaryCrossing_naturality (X : C) {m n : M.fusionBimodule.carrier} (f : m ⟶ n) :
    A.obj X ⊴ₗ f ≫ (M.boundaryCrossing s X n).hom =
      (M.boundaryCrossing s X m).hom ≫ f ⊵ᵣ X := by
  rw [boundaryCrossing_hom,boundaryCrossing_hom,Category.assoc]
  erw [M.translation.naturality_assoc ((R).obj (A.obj X)) f]
  exact congrArg ((M.translation.iso ((R).obj (A.obj X)) m).hom ≫ ·)
    (action_exchange f (s.hom.app X).f).symm

end PicardModule

namespace PicardModule
open FusionCenter BraidedAut
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]
local notation "S" a => F.obj (Discrete.mk a)
local notation "Act" a => Functor.obj (BraidedAut.action D) (Discrete.mk a)
local notation "R" => reverseBraided (A := C)

/-- Crossings realizing a prescribed action agree with its tensorator
on each pair of objects in the universal relative product. The contraction
uses the middle balancing at the transformed charge. -/
theorem exists_sectorCrossing
    (w : letI := monoidal k C nd
         letI := boundaryMonoidal k C nd
         MonoidallyIsomorphic (F ⋙ (boundaryEquivalence k C nd).functor) D) :
    ∃ t : ∀ g : G, (Act g) ⋙ R ⋙ (S g).centralTransport ≅ R,
      (∀ g, (t g).hom.IsMonoidal) ∧
      ∀ (a b : G) (X : C) (m : (S a).fusionBimodule.carrier) (n : (S b).fusionBimodule.carrier),
        let V := sectorTensor.{u,z} nd F a b
        let y := V.tensor.obj.toFunctor.obj (m,n)
        ((actionMul D (Discrete.mk a) (Discrete.mk b)).hom.app X) ⊵ₗ y ≫
            ((S (a*b)).boundaryCrossing (t (a*b)) X y).hom ≫ (V.outer.rightIso m n X).hom =
          (V.outer.leftIso ((Act a).obj ((Act b).obj X)) m n).hom ≫
            V.tensor.obj.contract ((Act b).obj X)
              ((S a).boundaryCrossing (t a) ((Act b).obj X) m).hom
              ((S b).boundaryCrossing (t b) X n).hom := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  obtain ⟨s,h⟩ := coherentTransport_negative.{u,z} nd
  obtain ⟨i,hi⟩ := w.symm
  let t g := s.onAction i (Discrete.mk g)
  refine ⟨t, fun g => s.onAction_monoidal i (Discrete.mk g), ?_⟩
  intro a b X m n
  have r := (sectorTensor_realizes.{u,z} nd F a b).section_product
    ((R).map ((actionMul D (Discrete.mk a) (Discrete.mk b)).hom.app X))
    ((t a).hom.app ((Act b).obj X)) ((t b).hom.app X) ((t (a*b)).hom.app X)
    (s.onAction_mul i h (Discrete.mk a) (Discrete.mk b) X) m n
  dsimp only
  rw [boundaryCrossing_hom,Category.assoc]
  exact r

end PicardModule

end CatLib
