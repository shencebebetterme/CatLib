/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The sector identities follow the conventions of quantum-topology 4934c65,
TensorCat/Picard/LiftRealisation.lean. Proofs use CatLib central transport.
-/
module

public import CatLib.FusionCategory.Grading.PicardModuleProduct
public import CatLib.FusionCategory.Grading.PicardCrossingTensor

/-! # Twisted left actions of a braided group action

On a Picard sector, both arguments of the passage from right to left
are left actions. Expanding the central comparison exhibits the two
braidings and their order, as well as the balancing in a product.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal PositiveAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)

section
variable (M : PicardModule k C) {A : C ⥤ C}
    (s : A ⋙ reverseBraided (A := C) ⋙ M.centralTransport ≅ reverseBraided (A := C))
local notation "B" => M.fusionBimodule

omit [IsAlgClosed k] [CharZero k] in
/-- Simultaneous naturality in the charge and the sector object. -/
theorem twist_naturality {X Y : C} {m n : (B).carrier} (f : X ⟶ Y) (g : m ⟶ n) :
    (f ⊙ₗₘ g) ≫ (M.boundaryCrossing s Y n).inv =
      (M.boundaryCrossing s X m).inv ≫ (A.map f ⊙ₗₘ g) := by
  apply (Iso.eq_inv_comp _).mpr
  rw [← Category.assoc]
  apply (Iso.comp_inv_eq _).mpr
  rw [actionHom_def,actionHom_def,Category.assoc]
  rw [M.boundaryCrossing_naturality, M.boundaryCrossing_charge_assoc]
  rfl

/-- The action passes across the twist using the two positive braidings. -/
theorem twist_action (X Y : C) (m : (B).carrier) :
    (M.boundaryCrossing s X (Y ⊙ₗ m)).inv =
      (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (αₗ Y X m).hom ≫
        Y ⊴ₗ (M.boundaryCrossing s X m).inv ≫ (αₗ Y (A.obj X) m).inv ≫
        (β_ Y (A.obj X)).hom ⊵ₗ m ≫ (αₗ (A.obj X) Y m).hom := by
  have h : M.boundaryCrossing s X (Y ⊙ₗ m) =
      centralActionIso ((R).obj (A.obj X)) Y m ≪≫
        (actionLeft (B).carrier Y).mapIso (M.boundaryCrossing s X m) ≪≫
        (centralActionIso ((P).obj X) Y m).symm :=
    Iso.ext (boundaryCrossing_action.{u,z} M s X Y m)
  simp only [h,centralActionIso,Iso.trans_inv,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,
    Functor.mapIso_inv,Category.assoc]
  rfl

local notation "V" => reverseBraided (A := C) ⋙ CenterOpposite.functor C

omit [IsAlgClosed k] [CharZero k] in
private theorem negativeRightTensor (X Y : C) (m : (B).carrier) :
    (αₗ ((V).obj X).1 ((V).obj Y).1 m).inv ≫ (μ V X Y).f ⊵ₗ m =
      (αₗ X Y m).inv ≫ (β_ X Y).hom ⊵ₗ m ≫ (β_ Y X).hom ⊵ₗ m := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  change (αₗ (mop X) (mop Y) m).inv ≫ (μ V X Y).f.unmop ⊵ₗ m = _
  rw [M.positive_assoc_inv, SectionTransport.inverse_μ, Category.assoc]
  have e : (μ V X Y).f.unmop = (β_ Y X).hom := by
    change (μ (CenterOpposite.functor C) ((R).obj X) ((R).obj Y)).f.unmop ≫ 𝟙 _ = _
    rw [CenterOpposite.μ_unmop, Category.comp_id]
    rfl
  rw [e]

variable [A.Monoidal] [s.hom.IsMonoidal]

/-- Twisting a tensor product first applies the inverse braiding to reverse
the two charges, then crosses them one at a time. -/
theorem twist_tensor (X Y : C) (m : (B).carrier) :
    (M.boundaryCrossing s (X ⊗ Y) m).inv =
      (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom ≫ Y ⊴ₗ (M.boundaryCrossing s X m).inv ≫
        (αₗ Y (A.obj X) m).inv ≫ (β_ Y (A.obj X)).hom ⊵ₗ m ≫
        (αₗ (A.obj X) Y m).hom ≫ A.obj X ⊴ₗ (M.boundaryCrossing s Y m).inv ≫
        (αₗ (A.obj X) (A.obj Y) m).inv ≫ μ A X Y ⊵ₗ m := by
  let t := (αₗ (A.obj X) (A.obj Y) m).symm ≪≫
    (actionRight C m).mapIso (Functor.Monoidal.μIso A X Y)
  let q := (actionLeft (B).carrier (A.obj X)).mapIso (M.boundaryCrossing s Y m) ≪≫
    M.boundaryCrossing s X (Y ⊙ₗ m) ≪≫ (αₗ X Y m).symm ≪≫
      (actionRight C m).mapIso (β_ X Y) ≪≫ (actionRight C m).mapIso (β_ Y X)
  have h : t ≪≫ M.boundaryCrossing s (X ⊗ Y) m = q := by
    apply Iso.ext
    have w := boundaryCrossing_tensor.{u,z} M s X Y m
    rw [negativeRightTensor.{u,z} M] at w
    rw [Iso.trans_hom,show t.hom = (αₗ (A.obj X) (A.obj Y) m).inv ≫ μ A X Y ⊵ₗ m from rfl,
      Category.assoc]
    exact w
  have b : (M.boundaryCrossing s (X ⊗ Y) m).inv = q.inv ≫ t.hom := by
    rw [← h,Iso.trans_inv,Category.assoc,Iso.inv_hom_id, Category.comp_id]
  rw [b]
  simp only [q,Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,Category.assoc]
  erw [twist_action.{u,z} M s X Y m]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  change _ ≫ (β_ X Y).inv ⊵ₗ m ≫ (β_ X Y).hom ⊵ₗ m ≫ _ = _
  rw [← Category.assoc ((β_ X Y).inv ⊵ₗ m),← comp_actionHomLeft,Iso.inv_hom_id,
    id_actionHomLeft,Category.id_comp]
  rfl

end

open BraidedAut

variable {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]
local notation "S" a => F.obj (Discrete.mk a)
local notation "Act" a => Functor.obj (BraidedAut.action D) (Discrete.mk a)

/-- The twist for a product sector is given by the two individual
twists and the prescribed tensorator. Only left lineators and the
universal balancing occur in this formula. -/
theorem exists_sectorTwist
    (w : letI := monoidal k C nd
         letI := boundaryMonoidal k C nd
         MonoidallyIsomorphic (F ⋙ (boundaryEquivalence k C nd).functor) D) :
    ∃ t : ∀ g : G, (Act g) ⋙ R ⋙ (S g).centralTransport ≅ R,
      (∀ g, (t g).hom.IsMonoidal) ∧
      ∀ (a b : G) (X : C) (m : (S a).fusionBimodule.carrier) (n : (S b).fusionBimodule.carrier),
        let V := sectorTensor.{u,z} nd F a b
        let y := V.tensor.obj.toFunctor.obj (m,n)
        ((S (a*b)).boundaryCrossing (t (a*b)) X y).inv =
          (V.outer.leftIso X m n).hom ≫ (V.tensor.obj.balance m X n).hom ≫
          (V.tensor.obj.second m).map ((S b).boundaryCrossing (t b) X n).inv ≫
          (V.tensor.obj.balance m ((Act b).obj X) n).inv ≫
          (V.tensor.obj.first n).map ((S a).boundaryCrossing (t a) ((Act b).obj X) m).inv ≫
          (V.outer.leftIso ((Act a).obj ((Act b).obj X)) m n).inv ≫
          ((actionMul D (Discrete.mk a) (Discrete.mk b)).hom.app X) ⊵ₗ y := by
  obtain ⟨t,h,r⟩ := exists_sectorCrossing.{u,z} nd F D w
  refine ⟨t,h,?_⟩
  intro a b X m n
  let V := sectorTensor.{u,z} nd F a b
  let y := V.tensor.obj.toFunctor.obj (m,n)
  let i := (actionRight C y).mapIso ((actionMul D (Discrete.mk a) (Discrete.mk b)).app X)
  let j := (V.outer.leftIso ((Act a).obj ((Act b).obj X)) m n) ≪≫
    (V.tensor.obj.first n).mapIso ((S a).boundaryCrossing (t a) ((Act b).obj X) m) ≪≫
    V.tensor.obj.balance m ((Act b).obj X) n ≪≫
    (V.tensor.obj.second m).mapIso ((S b).boundaryCrossing (t b) X n)
  have e : i ≪≫ (S (a*b)).boundaryCrossing (t (a*b)) X y ≪≫ V.outer.rightIso m n X = j :=
    Iso.ext (r a b X m n)
  have u : ((S (a*b)).boundaryCrossing (t (a*b)) X y).inv =
      (V.outer.rightIso m n X).hom ≫ j.inv ≫ i.hom := by
    rw [← e, Iso.trans_inv, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  dsimp only
  rw [u, sectorTensor_isModuleProduct.{u,z} nd F a b m X n]
  simp only [j,Iso.trans_inv,Functor.mapIso_inv,Category.assoc]
  rfl

end CatLib.PicardModule
