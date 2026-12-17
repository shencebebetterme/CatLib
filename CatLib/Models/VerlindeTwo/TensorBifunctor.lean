/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:28:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import CatLib.Models.VerlindeTwo.TensorObject
public import CatLib.Models.VerlindeTwo.TensorNegligible

/-! # The actual tensor bifunctor on the trace quotient

The object part is the full product module, with its product basis.
On either side the tensor ideal property makes the map independent of
the representative. On simultaneous representatives it is the Kronecker
product, with no choice of simple decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {q : k} {hq : IsPrimitiveRoot q 8}
    {X X' X'' Y Y' Y'' : Summand hq}

local notation "P" => project hq

theorem tensorMap_id (X Y : Summand hq) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Subtype.ext Matrix.one_kronecker_one

theorem tensorMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' :=
  Subtype.ext (Matrix.mul_kronecker_mul f'.val f.val g'.val g.val)

theorem tensorMap_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap (f + f') g = tensorMap f g + tensorMap f' g :=
  Subtype.ext (Matrix.add_kronecker f.val f'.val g.val)

theorem tensorMap_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorMap f (g + g') = tensorMap f g + tensorMap f g' :=
  Subtype.ext (Matrix.kronecker_add f.val g.val g'.val)

theorem tensorMap_smul_left (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap (r • f) g = r • tensorMap f g :=
  Subtype.ext (Matrix.smul_kronecker r f.val g.val)

theorem tensorMap_smul_right (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap f (r • g) = r • tensorMap f g :=
  Subtype.ext (Matrix.kronecker_smul r f.val g.val)

def tensorLeftIso (hq : IsPrimitiveRoot q 8) (a b c : Weight) :
    tensorObj (pair hq a b) (alcove hq c) ≅ leftTriple hq a b c :=
  presentationIso _ _ _

def tensorRightIso (hq : IsPrimitiveRoot q 8) (a b c : Weight) :
    tensorObj (alcove hq a) (pair hq b c) ≅ rightTriple hq a b c :=
  presentationIso _ _ _

variable [CharZero k]

theorem tensorMap_radical_left (X : Summand hq) (g : Y ⟶ Y')
    (hg : g ∈ (qtrace hq).radical Y Y') :
    tensorMap (𝟙 X) g ∈ (qtrace hq).radical (tensorObj X Y) (tensorObj X Y') := by
  apply (radical_iff _ _ _).mpr
  exact ((radical_iff _ _ _).mp hg).tensorLeft g.property
    Y.presentation.resolve Y'.presentation.resolve Y'.presentation.relations X.presentation.relations

theorem tensorMap_radical_right (Y : Summand hq) (f : X ⟶ X')
    (hf : f ∈ (qtrace hq).radical X X') :
    tensorMap f (𝟙 Y) ∈ (qtrace hq).radical (tensorObj X Y) (tensorObj X' Y) := by
  apply (radical_iff _ _ _).mpr
  exact ((radical_iff _ _ _).mp hf).tensorRight f.property
    X.presentation.resolve X'.presentation.resolve Y.act

omit [CharZero k] in
theorem radical_sub {f g : X ⟶ X'} (h : (qtrace hq).relation f g) :
    f - g ∈ (qtrace hq).radical X X' := by
  rw [← (qtrace hq).map_zero_iff,(P).map_sub,sub_eq_zero]
  exact (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mpr h

def projectedLeft (X : Summand hq) : Summand hq ⥤ Quotient hq where
  obj Y := (P).obj (tensorObj X Y)
  map g := (P).map (tensorMap (𝟙 X) g)
  map_id Y := by rw [tensorMap_id,(P).map_id]
  map_comp g g' := by
    rw [← (P).map_comp,← tensorMap_comp,Category.id_comp]

def quotientLeft (X : Summand hq) : Quotient hq ⥤ Quotient hq :=
  CategoryTheory.Quotient.lift _ (projectedLeft X) fun Y Y' f g h => by
    change (P).map (tensorMap (𝟙 X) f) = (P).map (tensorMap (𝟙 X) g)
    have e : tensorMap (𝟙 X) (f - g) = tensorMap (𝟙 X) f - tensorMap (𝟙 X) g := by
      rw [eq_sub_iff_add_eq,← tensorMap_add_right,sub_add_cancel]
    rw [← sub_eq_zero,← (P).map_sub,← e,(qtrace hq).map_zero_iff]
    exact tensorMap_radical_left X _ (radical_sub h)

def leftTransformation (f : X ⟶ X') : quotientLeft X ⟶ quotientLeft X' where
  app Y := (P).map (tensorMap f (𝟙 Y.as))
  naturality := by
    rintro ⟨Y⟩ ⟨Y'⟩ ⟨g⟩
    change (P).map (tensorMap (𝟙 X) g) ≫ (P).map (tensorMap f (𝟙 Y')) =
      (P).map (tensorMap f (𝟙 Y)) ≫ (P).map (tensorMap (𝟙 X') g)
    rw [← (P).map_comp,← (P).map_comp,← tensorMap_comp,← tensorMap_comp,
      Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]

def projectedTensor (hq : IsPrimitiveRoot q 8) :
    Summand hq ⥤ Quotient hq ⥤ Quotient hq where
  obj X := quotientLeft X
  map f := leftTransformation f
  map_id X := by
    ext Y
    change (project hq).map (tensorMap (𝟙 X) (𝟙 Y.as)) = 𝟙 _
    rw [tensorMap_id,(project hq).map_id]
  map_comp f f' := by
    ext Y
    change (project hq).map (tensorMap (f ≫ f') (𝟙 Y.as)) =
      (project hq).map (tensorMap f (𝟙 Y.as)) ≫ (project hq).map (tensorMap f' (𝟙 Y.as))
    rw [← (project hq).map_comp,← tensorMap_comp,Category.id_comp]

/-- The tensor bifunctor induced on the quantum trace quotient. -/
def quotientTensor (hq : IsPrimitiveRoot q 8) :
    Quotient hq ⥤ Quotient hq ⥤ Quotient hq :=
  CategoryTheory.Quotient.lift _ (projectedTensor hq) fun X X' f g h => by
    ext Y
    change (project hq).map (tensorMap f (𝟙 Y.as)) = (project hq).map (tensorMap g (𝟙 Y.as))
    have e : tensorMap (f - g) (𝟙 Y.as) = tensorMap f (𝟙 Y.as) - tensorMap g (𝟙 Y.as) := by
      rw [eq_sub_iff_add_eq,← tensorMap_add_left,sub_add_cancel]
    rw [← sub_eq_zero,← (project hq).map_sub,← e,(qtrace hq).map_zero_iff]
    exact tensorMap_radical_right Y.as _ (radical_sub h)

theorem quotientTensor_obj (X Y : Summand hq) :
    ((quotientTensor hq).obj ((P).obj X)).obj ((P).obj Y) = (P).obj (tensorObj X Y) := rfl

theorem quotientTensor_obj_map (X : Summand hq) (g : Y ⟶ Y') :
    ((quotientTensor hq).obj ((P).obj X)).map ((P).map g) =
      (P).map (tensorMap (𝟙 X) g) := rfl

theorem quotientTensor_map_app (f : X ⟶ X') (Y : Summand hq) :
    ((quotientTensor hq).map ((P).map f)).app ((P).obj Y) =
      (P).map (tensorMap f (𝟙 Y)) := rfl

theorem quotientTensor_map (f : X ⟶ X') (g : Y ⟶ Y') :
    ((quotientTensor hq).map ((P).map f)).app ((P).obj Y) ≫
      ((quotientTensor hq).obj ((P).obj X')).map ((P).map g) = (P).map (tensorMap f g) := by
  rw [quotientTensor_map_app,quotientTensor_obj_map,← (P).map_comp,
    ← tensorMap_comp,Category.comp_id,Category.id_comp]

variable (hq)

instance quotientTensorAdditive : (quotientTensor hq).Additive where
  map_add := by
    rintro ⟨X⟩ ⟨X'⟩ ⟨f⟩ ⟨g⟩
    ext Y
    change (P).map (tensorMap (f+g) (𝟙 Y.as)) =
      (P).map (tensorMap f (𝟙 Y.as)) + (P).map (tensorMap g (𝟙 Y.as))
    rw [tensorMap_add_left,(P).map_add]

instance quotientTensorLinear : (quotientTensor hq).Linear k where
  map_smul := by
    rintro ⟨X⟩ ⟨X'⟩ ⟨f⟩ r
    ext Y
    change (P).map (tensorMap (r • f) (𝟙 Y.as)) = r • (P).map (tensorMap f (𝟙 Y.as))
    rw [tensorMap_smul_left,(P).map_smul]

instance quotientTensorObjAdditive (X : Quotient hq) : ((quotientTensor hq).obj X).Additive where
  map_add := by
    rintro ⟨Y⟩ ⟨Y'⟩ ⟨f⟩ ⟨g⟩
    change (P).map (tensorMap (𝟙 X.as) (f+g)) =
      (P).map (tensorMap (𝟙 X.as) f) + (P).map (tensorMap (𝟙 X.as) g)
    rw [tensorMap_add_right,(P).map_add]

instance quotientTensorObjLinear (X : Quotient hq) : ((quotientTensor hq).obj X).Linear k where
  map_smul := by
    rintro ⟨Y⟩ ⟨Y'⟩ ⟨f⟩ r
    change (P).map (tensorMap (𝟙 X.as) (r • f)) = r • (P).map (tensorMap (𝟙 X.as) f)
    rw [tensorMap_smul_right,(P).map_smul]

instance quotientTensorFlipAdditive (Y : Quotient hq) :
    ((quotientTensor hq).flip.obj Y).Additive where
  map_add {_ _} {f g} := congrArg (fun t => t.app Y)
    ((quotientTensor hq).map_add (f := f) (g := g))

instance quotientTensorFlipLinear (Y : Quotient hq) :
    ((quotientTensor hq).flip.obj Y).Linear k where
  map_smul f r := congrArg (fun t => t.app Y) ((quotientTensor hq).map_smul r f)

end CatLib.VerlindeTwo.Summand
