/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
public import CatLib.TwoCategory.CentralEndTransparent
public import CatLib.TensorCategory.Equivalence.Tensor

@[expose] public section
/-! # The actions on the unit of an object of a linear Gray category -/

universe w u

open CategoryTheory MonoidalCategory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification.WittVertices

section Unit

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}

/-- Acting on the left of a unit is the identity. -/
theorem actLeft_unit (i : ι) : D.actLeft (D.unit i) = 𝟭 (D.EndUnit i) :=
  eq_of_heq ((LinearTwoCat.comp_castEnd_heq (D.tensor_unit (D.unit i)) _).trans
    (D.left_unit (D.unit i) (D.unit i)))

/-- Acting on the right of a unit is the identity. -/
theorem actRight_unit (i : ι) : D.actRight (D.unit i) = 𝟭 (D.EndUnit i) :=
  eq_of_heq ((LinearTwoCat.comp_castEnd_heq (D.unit_tensor (D.unit i)) _).trans
    (D.right_unit (D.unit i) (D.unit i)))

/-- Past a unit, the square of a compatibility commutes for any family of isomorphisms. -/
theorem halfBraiding_unit_square {E : Type*} [Category E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] (J : D.CentralFunctor E) (e : E) (i : ι)
    {a : D.EndUnit i} (η : a ⟶ (J.fn i).obj e) {P : D.unit i ⟶ D.unit i}
    (h₁ : P = (D.actLeft (D.unit i)).obj a) (h₂ : P = (D.actRight (D.unit i)).obj a) :
    𝟙 P ≫ eqToHom h₁ ≫ (D.actLeft (D.unit i)).map η =
      eqToHom h₂ ≫ (D.actRight (D.unit i)).map η ≫ (J.halfBraiding e (D.unit i)).hom := by
  have hL := Functor.congr_hom (actLeft_unit (D := D) i) η
  have hR := Functor.congr_hom (actRight_unit (D := D) i) η
  have hb : (J.halfBraiding e (D.unit i)).hom =
      eqToHom ((Functor.congr_obj (actRight_unit i) _).trans
        (Functor.congr_obj (actLeft_unit i) _).symm) :=
    eq_of_heq ((LinearGrayCat.CentralEnd.halfBraiding_unit (J.obj e) i).trans
      ((congr_arg_heq (fun z => 𝟙 z) (Functor.congr_obj (actRight_unit i) _).symm).trans
        (eqToHom_heq_id_dom _ _ _).symm))
  rw [hL, hR, hb]
  simp

end Unit

end CatLib.HigherCategory.MultifusionClassification.WittVertices
