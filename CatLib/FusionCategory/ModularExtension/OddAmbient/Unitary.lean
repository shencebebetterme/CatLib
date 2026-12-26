/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.OddAmbient.Braiding
public import CatLib.FusionCategory.Unitarity.Spherical.Positive

@[expose] public section
open CatLib
/-! # The dagger of the extension by the odd objects -/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace CatLib.FusionCategory

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

namespace Coefficients

variable {A : OddAmbient B} (K : A.Coefficients)

/-- The associator of the extension is unitary. -/
theorem dagger_assocHom (X Y W : A.carrier) :
    A.unitary.dagger (K.assocHom X Y W) = K.assocInv X Y W := by
  let := A.unitary.toDaggerCategory
  have := A.unitary.toUnitaryMonoidalCategory
  simp only [assocHom, assocInv, A.unitary.dagger_comp, A.dagger_prodι, A.dagger_prodπ,
    UnitaryMonoidalCategory.dagger_whiskerRight,
    UnitaryMonoidalCategory.dagger_whiskerLeft, A.dagger_oddScale₃,
    UnitaryMonoidalCategory.dagger_associator, K.conj_assocScalar, Category.assoc]

/-- The braiding of the extension is unitary. -/
theorem dagger_braidHom (X Y : A.carrier) :
    A.unitary.dagger (K.braidHom X Y) = K.braidInv X Y := by
  simp only [braidHom, braidInv, A.unitary.dagger_comp, A.dagger_prodι, A.dagger_prodπ,
    A.dagger_oddScale₂, A.unitary.dagger_braiding, Category.assoc]

/-- The dagger of the extension. -/
def monoidalUnitary : MonoidalUnitaryStructure K.Extension := by
  let := A.unitary.toDaggerCategory
  have := A.unitary.toUnitaryMonoidalCategory
  exact {
    dagger f := K.homMk (A.unitary.dagger f.hom)
    dagger_id X := K.hom_ext (A.unitary.dagger_id X.obj)
    dagger_comp f g := K.hom_ext (A.unitary.dagger_comp f.hom g.hom)
    dagger_dagger f := K.hom_ext (A.unitary.dagger_dagger f.hom)
    add f g := K.hom_ext (A.unitary.add f.hom g.hom)
    smul z f := K.hom_ext (A.unitary.smul z f.hom)
    eq_zero_of_dagger_comp_self f h :=
      K.hom_ext (A.unitary.eq_zero_of_dagger_comp_self f.hom (congrArg InducedCategory.Hom.hom h))
    tensor_dagger f g := K.hom_ext (A.dagger_prodHom f.hom g.hom)
    associator_unitary X Y W := K.hom_ext (K.dagger_assocHom X.obj Y.obj W.obj)
    leftUnitor_unitary X := K.hom_ext (by
      simp [leftUnitorHom, A.unitary.dagger_comp, A.dagger_prodι, UnitaryMonoidalCategory.dagger_leftUnitor]
      rfl)
    rightUnitor_unitary X := K.hom_ext (by
      simp [rightUnitorHom, A.unitary.dagger_comp, A.dagger_prodι, UnitaryMonoidalCategory.dagger_rightUnitor]
      rfl) }

/-- The dagger makes the braided extension unitary. -/
def unitary : UnitaryStructure K.Extension :=
  { K.monoidalUnitary with
    dagger_braiding := fun X Y => K.hom_ext (K.dagger_braidHom X.obj Y.obj) }

/-- The extension is unitary. -/
theorem isUnitary : IsUnitary K.Extension :=
  ⟨K.unitary⟩

end Coefficients

end OddAmbient

end CatLib.FusionCategory

end
