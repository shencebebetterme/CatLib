/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:57:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Involution
public import CatLib.TensorCategory.Deequivariantization.PointedDescent
public import CatLib.FusionCategory.Grading.EvenSimple
public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.GroupTheory.CyclicTwo
import CatLib.FusionCategory.NearIntegral.Complement

/-! # The Tannakian subcategory of central invertibles and its quotient -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses CyclicTwo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
universe u v

local notation "T" => table Model.izumiEquivariantization
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
local notation "L" => SimpleClass (Center C)
local notation "P" => invertibles ℂ (Center C)

private theorem boson_dimension {B : Type*} [Category* B] [BraidedFusionCategory ℂ B]
    {X : B} [Simple X] (sq : X ⊗ X ≅ 𝟙_ B) (self : (β_ X X).hom = 𝟙 _) :
    drinfeldDimension ℂ X = 1 := by
  change (TensorCategory.unitEndEquiv (k := ℂ) (C := B)).symm
    (leftQuantumTrace (drinfeldIso X).hom) = 1
  rw [BosonAlgebra.drinfeld_trace sq self]
  exact (TensorCategory.unitEndEquiv (k := ℂ) (C := B)).symm.toRingEquiv.toRingHom.map_one'

private theorem tannakian_boson {B : Type*} [Category* B] [BraidedFusionCategory ℂ B]
    [Fintype (SimpleClass B)] (z : SimpleClass B)
    (sq : z.rep ⊗ z.rep ≅ 𝟙_ B) (self : (β_ z.rep z.rep).hom = 𝟙 _) :
    ∃ S : ClosedSimpleClasses ℂ B, S.Tannakian ∧ S.mem z := by
  have cent : Centralizes z.rep z.rep := by
    change (β_ z.rep z.rep).hom ≫ (β_ z.rep z.rep).hom = _
    rw [self,Category.id_comp]
  exact exists_tannakian_of_self (k := ℂ) z cent
    ⟨1,by rw [Nat.cast_one]; exact boson_dimension sq self⟩

attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting ClosedSimpleClasses.fusionCategory
include h
variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] in
theorem pointed_image (ff : ((P).property.ι ⋙ Center.forget C).FullyFaithful) :
    FusionImage.classes ℂ _ ff = invertibles ℂ C := by
  let F := (P).property.ι ⋙ Center.forget C
  let S := FusionImage.classes ℂ F ff
  refine le_antisymm (fun i hi => FusionImage.image_invertible F ff
    (invertibles_pointed ℂ (Center C)) i hi) ?_
  obtain ⟨z,⟨j⟩,⟨sq⟩,_⟩ := central_involution h
  have inv : IsTensorInvertible z.rep := ⟨_,⟨sq⟩,⟨sq⟩⟩
  intro i hi
  rcases (invertible_iff h i).mp hi with rfl|rfl
  · rw [unit_label h]
    exact S.unit
  · exact ⟨⟨z.rep,((P).simple_rep _).mpr inv⟩,⟨j⟩⟩

omit [Fintype (SimpleClass (Center C))] in
/-- The only invertible simple classes of the center are the tensor unit
and the unique lift of the nontrivial invertible simple. -/
theorem central_invertible_iff {z : L} (inv : IsTensorInvertible z.rep)
    (j : z.rep.1 ≅ (e 1).rep) (i : L) :
    IsTensorInvertible i.rep ↔ i = fusionUnitClass ℂ ∨ i = z := by
  constructor
  case mpr =>
    rintro (rfl|rfl)
    · exact (P).unit
    · exact inv
  intro hi
  let a : IsTensorInvertible i.rep.1 := IsTensorInvertible.map hi (Center.forget C)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := a.simple
  let y := SimpleClass.of i.rep.1
  have occ := (invertible_iff h y).mp (a.of_iso (SimpleClass.repOfIso _).symm)
  rcases occ with eq|eq
  · have f := (SimpleClass.repOfIso i.rep.1).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (eq.trans (unit_label h))) ≪≫ fusionUnitClassRepIso ℂ
    obtain ⟨g⟩ := diagonal.unit_lift h i.rep f
    exact Or.inl (SimpleClass.eq_of_iso (g ≪≫ (fusionUnitClassRepIso ℂ).symm))
  · have iso := (SimpleClass.repOfIso i.rep.1).symm ≪≫
      eqToIso (congrArg SimpleClass.rep eq) ≪≫ j.symm
    exact Or.inr (diagonal.lift_injective h hi inv iso)

theorem central_tannakian : (P).Tannakian := by
  obtain ⟨z,⟨j⟩,⟨sq⟩,self⟩ := central_involution h
  have inv : IsTensorInvertible z.rep := ⟨_,⟨sq⟩,⟨sq⟩⟩
  obtain ⟨S,tan,mem⟩ := tannakian_boson z sq self
  apply tan.of_le
  intro i hi
  rcases (central_invertible_iff h inv j i).mp hi with rfl|rfl
  · exact S.unit
  · exact mem

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem central_representation :
    ∃ (J : FDRep ℂ Two ⥤ Center C) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ)
      (_ : (J ⋙ Center.forget C).Full) (_ : (J ⋙ Center.forget C).Faithful),
      (J ⋙ Center.forget C).essImage = pointedSubcategory := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let F := (P).property.ι ⋙ Center.forget C
  let : F.Full := diagonal.pointed_forget_full h
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let := SimpleClass.fintype ℂ (P).Category
  have card : Nat.card Two = 2 := Nat.card_eq_fintype_card.trans (by decide +kernel)
  have m : (P).fpDim = Nat.card Two := by
    rw [card,Nat.cast_ofNat]
    exact (FusionImage.fpDim ℂ F ff).symm.trans
      ((congrArg ClosedSimpleClasses.fpDim (pointed_image h ff)).trans (pointed_mass h))
  exact Deequivariantization.pointed_representation Two (by rw [card]; decide)
    (central_tannakian h) m (diagonal.pointed_forget_full h) (pointed_image h)

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem tensor_descent :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (E : C ≌ EquivariantObject Two D) (_ : E.functor.Monoidal) (_ : E.functor.Additive)
      (_ : E.functor.Linear ℂ), ∀ i : SimpleClass C, IsTensorInvertible i.rep →
        IsSumOfTensorUnits (E.functor.obj i.rep).obj := by
  obtain ⟨J,br,add,lin,full,faithful,image⟩ := central_representation h
  exact Deequivariantization.pointed_descent Two J image

end CatLib.RankFive.Izumi
