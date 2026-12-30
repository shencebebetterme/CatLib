/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:53:44 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Recognition
public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.FusionCategory.Grading.CentralPointed

/-! # Descent by central lifts of a pointed subcategory

The ambient fusion category need not have a braiding. Full faithfulness
on the pointed part of its center identifies the underlying image.
The comparison with the equivariantization sends every invertible to
a sum of tensor units after forgetting the equivariance.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    (G : Type w) [Group G]
section
attribute [local instance] ClosedSimpleClasses.fusionCategory fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option quotPrecheck false
local notation "P" => invertibles k (Center C)

/-- Choose a central embedding for a prescribed group of prime order. -/
theorem pointed_representation [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] (prime : (Nat.card G).Prime)
    (tan : (P).Tannakian) (mass : (P).fpDim = Nat.card G)
    (full : ((P).property.ι ⋙ Center.forget C).Full)
    (image : ∀ ff : ((P).property.ι ⋙ Center.forget C).FullyFaithful,
      FusionImage.classes k _ ff = invertibles k C) :
    ∃ (J : FDRep k G ⥤ Center C) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k)
      (_ : (J ⋙ Center.forget C).Full) (_ : (J ⋙ Center.forget C).Faithful),
      (J ⋙ Center.forget C).essImage = pointedSubcategory := by
  obtain ⟨W⟩ := representation_of_recognition G (P) tan mass (recognizes_prime G prime (P))
  let J := W.equiv.functor ⋙ (P).property.ι
  let F := (P).property.ι ⋙ Center.forget C
  let : F.Full := full
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  refine ⟨J,inferInstance,inferInstance,inferInstance,
    inferInstanceAs (W.equiv.functor ⋙ F).Full,inferInstance,?_⟩
  rw [← invertibles_property k C,← image ff]
  funext X
  apply propext
  rw [FusionImage.property]
  constructor
  · rintro ⟨V,⟨i⟩⟩
    exact ⟨W.equiv.functor.obj V,⟨i⟩⟩
  rintro ⟨Y,⟨i⟩⟩
  exact ⟨W.equiv.inverse.obj Y,⟨F.mapIso (W.equiv.counitIso.app Y) ≪≫ i⟩⟩

end

/-- De-equivariantization and the carrier condition on the full pointed kernel. -/
theorem pointed_descent [Fintype G] (J : FDRep k G ⥤ Center C) [J.Braided] [J.Additive]
    [J.Linear k] [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful]
    (image : (J ⋙ Center.forget C).essImage = pointedSubcategory) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory k D)
      (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D)
      (E : C ≌ EquivariantObject G D) (_ : E.functor.Monoidal) (_ : E.functor.Additive)
      (_ : E.functor.Linear k), ∀ i : SimpleClass C, IsTensorInvertible i.rep →
        IsSumOfTensorUnits (E.functor.obj i.rep).obj := by
  let := SimpleClass.fintype k C
  let F := J ⋙ Center.forget C
  let := moduleFusion J
  let := Deequivariantization.action F
  let := Deequivariantization.tensorAction J
  let : NeZero (Fintype.card G : k) := ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  let E := centralRecovery J
  let : E.functor.Monoidal := centralRecoveryMonoidal J
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext (Monad.Algebra.Hom.ext
    (MonoidalLinear.smul_whiskerRight r f (algebra F).X))⟩
  refine ⟨Modules F,inferInstance,inferInstance,inferInstance,inferInstance,
    E,inferInstance,inferInstance,inferInstance,?_⟩
  intro i inv
  have mem : F.essImage i.rep := by
    rw [show F.essImage = _ from image,← ClosedSimpleClasses.invertibles_property k C,
      ClosedSimpleClasses.simple_rep]
    exact inv
  obtain ⟨V,⟨iso⟩⟩ := mem
  exact ((recoveryRepFrame J).isSumOfTensorUnits V).iso
    ((E.functor ⋙ EquivariantObject.forget G _).mapIso iso)

end CatLib.Deequivariantization
