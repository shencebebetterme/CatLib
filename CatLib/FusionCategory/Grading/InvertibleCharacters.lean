/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-27 11:55:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UniversalCharacter
public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.TensorCategory.Distinguished.RadfordPowerFinite
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Universal degrees and characters of the invertible objects

In a nondegenerate braided fusion category the monodromy of invertibles
identifies them with characters of the universal grading. Finite biduality
then identifies universal degrees with characters of the invertibles.
See Drinfeld, Gelaki, Nikshych and Ostrik, *On braided fusion categories I*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Pointed
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The simple objects in the pointed part are precisely the invertibles. -/
theorem simple_and_pointedSubcategory_iff (X : C) :
    Simple X ∧ pointedSubcategory X ↔ IsTensorInvertible X := by
  let := SimpleClass.fintype k C
  let := FusionCategory.simpleUnit (C := C) k
  constructor
  · rintro ⟨s,h⟩
    rw [← ClosedSimpleClasses.invertibles_property k C] at h
    have inv : IsTensorInvertible (SimpleClass.of X).rep :=
      ((ClosedSimpleClasses.invertibles k C).simple_rep _).mp
        (((ClosedSimpleClasses.invertibles k C).property).prop_of_iso (SimpleClass.repOfIso X).symm h)
    exact inv.of_iso (SimpleClass.repOfIso X)
  · exact fun inv => ⟨inv.simple, fun _ _ _ incl => incl X inv⟩

end Pointed

namespace FusionGrading.IsUniversal

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  {γ : FusionGrading k C G} (h : γ.IsUniversal) (nd : IsMugerNondegenerate C)

/-- The canonical pairing of universal degrees with invertibles is perfect. -/
def invertibleCharacterEquiv : G ≃* ((Skeleton C)ˣ →* kˣ) := by
  let : CommGroup G := { (inferInstance : Group G) with
    mul_comm := isMulCommutative_iff.mp h.isMulCommutative }
  let := fusionUniversalGradingGroup_finite k C
  let : Finite G := Finite.of_equiv _ h.equiv.toEquiv
  exact (CommGroup.monoidHomMonoidHomEquiv G k).symm.trans
    ((TensorIdentityAut.monodromyEquiv k nd).trans h.characterEquiv).symm.monoidHomCongrLeft

/-- The double braiding with a homogeneous object evaluates the corresponding character. -/
theorem invertibleCharacterEquiv_spec (u : (Skeleton C)ˣ) {g : G} {X : C}
    (hx : γ.component k C g X) :
    (doubleBraiding ((fromSkeleton C).obj u.val) X).hom =
      (h.invertibleCharacterEquiv nd g u : k) • 𝟙 (((fromSkeleton C).obj u.val) ⊗ X) := by
  rw [← TensorIdentityAut.ofInvertible_spec (TensorIdentityAut.invertibleRepresentative u),
    h.characterEquiv_spec _ hx, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  rfl

end FusionGrading.IsUniversal
end CatLib
