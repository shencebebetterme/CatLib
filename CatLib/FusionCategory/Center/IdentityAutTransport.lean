module

public import CatLib.FusionCategory.Center.IdentityAut
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Naturality of the monodromy isomorphism

For a braided equivalence `F : C ≌ D`, the action on invertible objects
`[X] ↦ [F X]` corresponds to transport of tensor automorphisms by conjugation.
Thus the isomorphism of coefficient groups used in the obstruction theory
of extensions respects the given action. See Etingof, Nikshych and Ostrik,
*Fusion categories and homotopy theory*, §§5–6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace CatLib
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A strong monoidal functor carries a two-sided tensor inverse to a
two-sided tensor inverse, using its tensorators and unit constraint. -/
theorem IsTensorInvertible.map {X : C} (hx : IsTensorInvertible X)
    (F : C ⥤ D) [F.Monoidal] : IsTensorInvertible (F.obj X) := by
  obtain ⟨Y, ⟨e⟩, ⟨f⟩⟩ := hx
  exact ⟨F.obj Y,
    ⟨Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩,
    ⟨Functor.Monoidal.μIso F Y X ≪≫ F.mapIso f ≪≫ (Functor.Monoidal.εIso F).symm⟩⟩

variable [BraidedCategory C] [BraidedCategory D]

/-- The tensorator of a lax braided functor intertwines the two monodromies. -/
@[reassoc] theorem μ_map_doubleBraiding (F : C ⥤ D) [F.LaxBraided] (X Y : C) :
    μ F X Y ≫ F.map (doubleBraiding X Y).hom =
      (doubleBraiding (F.obj X) (F.obj Y)).hom ≫ μ F X Y := by
  simp only [doubleBraiding, Iso.trans_hom, F.map_comp, Category.assoc,
    Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided]

namespace TensorIdentityAut

/-- The monodromy character on `F X` at `F Y` is the image of the character
on `X` at `Y`. No equivalence or dominance is needed for this formula. -/
theorem ofInvertible_map_app (F : C ⥤ D) [F.Braided] {X : C} (hx : IsTensorInvertible X)
    (Y : C) : (ofInvertible (hx.map F)).app (F.obj Y) = F.map ((ofInvertible hx).app Y) := by
  let := (hx.map F).isEquivalence_tensorLeft
  apply (tensorLeft (F.obj X)).map_injective
  change F.obj X ◁ (ofInvertible (hx.map F)).app (F.obj Y) =
    F.obj X ◁ F.map ((ofInvertible hx).app Y)
  apply (cancel_mono (μ F X Y)).mp
  rw [ofInvertible_spec, μ_natural_right, ofInvertible_spec, μ_map_doubleBraiding]

/-- Transport along a braided equivalence takes the character of `X`
to the character of `F X`. -/
theorem transport_ofInvertible (e : C ≌ D) [e.functor.Braided] {X : C} (hx : IsTensorInvertible X) :
    transport e (ofInvertible hx) = ofInvertible (hx.map e.functor) := by
  apply ext_of_equivalence e
  intro Y
  rw [transport_app, ofInvertible_map_app]

/-- Naturality of the group homomorphism `Inv(C) → Aut⊗(𝟭 C)`
for arbitrary braided monoidal categories. -/
theorem monodromyHom_natural (e : C ≌ D) [e.functor.Braided] (u : (Skeleton C)ˣ) :
    transportEquiv e (monodromyHom C u) = monodromyHom D (Units.mapEquiv (Skeleton.mulEquiv e) u) := by
  change transport e (ofInvertible (invertibleRepresentative u)) = _
  rw [transport_ofInvertible]
  apply ofInvertible_congr
  exact (fromSkeletonToSkeletonIso _).symm

end TensorIdentityAut
end

namespace TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The coefficient isomorphism commutes with the action of every braided
equivalence, expressed by conjugation on `Aut⊗(𝟭 C)` and by `[X] ↦ [F X]` on `Inv(C)`. -/
theorem monodromyEquiv_natural (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (ndC : IsMugerNondegenerate C) (ndD : IsMugerNondegenerate D)
    (e : C ≌ D) [e.functor.Braided] (u : (Skeleton C)ˣ) :
    transportEquiv e (monodromyEquiv k ndC u) =
      monodromyEquiv k ndD (Units.mapEquiv (Skeleton.mulEquiv e) u) :=
  monodromyHom_natural e u

end TensorIdentityAut
end CatLib
