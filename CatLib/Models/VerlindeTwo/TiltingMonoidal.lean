/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:27:06 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TiltingComparison
public import CatLib.Models.VerlindeTwo.QuantumQuotient
public import CatLib.Models.VerlindeTwo.ThreePoint
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Tensor comparison of the level-two trace quotients

The tilting quotient uses the tensor product on representatives. For
the level-two quotient the tensor product is transported from graded
multiplicity spaces. Descending in the direction from tiltings therefore
retains the Clebsch–Gordan tensorator of the level-two projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory QuantumSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "u" => parameter hq
local notation "T" => tiltingQuotientEquivalence hq
local notation "S" => tiltingEquivalence hq

/-- On the list of simple objects the comparison uses the existing
highest-weight equivalence with the level-two fusion rule. -/
def tiltingSimpleIso (a : Weight) :
    (T).functor.obj (Summand.V hq a) ≅
      Weyl.simpleObject (levelTwoRoot hq) (highestEquiv a) :=
  quotientGeneratorIso hq a

local instance levelTwoStable : TensorStable (Tilting.qtrace u).relation :=
  Weyl.tensorStable (levelTwoRoot hq)

/-- The inverse comparison is the descent of the level-two projection
after changing the generating family. -/
def inverseProjectionIso :
    Tilting.project u ⋙ (T).inverse ≅ (S).inverse ⋙ Summand.project hq :=
  (Tilting.qtrace u).descendIso (Summand.qtrace hq) (S).inverse
    (fun _ _ f => (Generators.Summand.change_radical_iff (fundamentalRefines hq) f).mpr)

instance : NatTrans.IsMonoidal (inverseProjectionIso hq).hom := by
  unfold inverseProjectionIso
  infer_instance

instance quotientComparisonMonoidal : (T).functor.Monoidal :=
  (T).symm.inverseMonoidal

instance quotientComparisonIsMonoidal : (T).IsMonoidal := by
  have : (T).symm.IsMonoidal := by infer_instance
  exact (T).symm.isMonoidal_symm

open CategoryTheory.Functor
local notation "P" => Summand.project hq
local notation "Q" => Tilting.project u

/-- The forward projection square has identity components. -/
def projectionIso : (P) ⋙ (T).functor ≅ (S).functor ⋙ (Q) := Iso.refl _

private theorem monoidalUnit {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] (e : A ≌ B)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    NatTrans.IsMonoidal e.unitIso.hom :=
  inferInstanceAs e.unit.IsMonoidal

/-- Reflect the tensor identities along the inverse equivalence. Its
projection square is monoidal by descent, and the two units agree on
representatives. -/
instance projectionIso_isMonoidal : NatTrans.IsMonoidal (projectionIso hq).hom := by
  have : (T).inverse.Faithful := (T).fullyFaithfulInverse.faithful
  have : (S).unit.IsMonoidal := monoidalUnit (S)
  have : (T).unitIso.hom.IsMonoidal := monoidalUnit (T)
  suffices (whiskerRight (projectionIso hq).hom (T).inverse).IsMonoidal from
    isMonoidal_of_whiskerRight (T).inverse _
  have eq : whiskerRight (projectionIso hq).hom (T).inverse =
      (Functor.associator (P) (T).functor (T).inverse).hom ≫
      whiskerLeft (P) (T).unitIso.inv ≫ (P).rightUnitor.hom ≫ (P).leftUnitor.inv ≫
      whiskerRight (S).unit (P) ≫ (Functor.associator (S).functor (S).inverse (P)).hom ≫
      whiskerLeft (S).functor (inverseProjectionIso hq).inv ≫
      (Functor.associator (S).functor (Q) (T).inverse).inv := by
    ext X
    simp only [whiskerRight_app, whiskerLeft_app, NatTrans.comp_app, associator_hom_app,
      associator_inv_app, leftUnitor_inv_app, rightUnitor_hom_app, Category.id_comp,
      Category.comp_id]
    change (T).inverse.map (𝟙 _) = (T).unitIso.inv.app ((P).obj X) ≫ 𝟙 _ ≫
      (T).unitIso.hom.app ((P).obj X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    rfl
  rw [eq]
  infer_instance

end CatLib.VerlindeTwo
