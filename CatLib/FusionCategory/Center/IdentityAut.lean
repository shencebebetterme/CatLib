/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:08:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # Monodromy identifies the first obstruction coefficients

For a nondegenerate braided fusion category `C`, the monodromy map
`Inv(C) ≃ Aut⊗(𝟭 C)` is an isomorphism. Its kernel consists of transparent
invertibles. Given an automorphism `s`, factor the central lift of the unit
twisted by `s` as the product of the positive lift of `X` and the negative
lift of `Y`. Forgetting gives `X ⊗ Y ≅ 𝟙`. The character of this product
is the monodromy of `X`, since the negative lift has trivial character.

See EGNO, *Tensor Categories*, Proposition 8.20.12, and Etingof, Nikshych
and Ostrik, *Fusion categories and homotopy theory*, §§5–6.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.TensorIdentityAut
open FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The reversed central lift has character `1` for every object. -/
theorem reverse_hasCharacter (Y : C) :
    (1 : TensorIdentityAut C).HasCharacter (reverseBraided.obj Y) := by
  intro U
  change Y ◁ 𝟙 U ≫ (β_ U Y).inv = (β_ U Y).inv
  rw [whiskerLeft_id, Category.id_comp]

/-- A factorization of the twisted central unit determines an inverse pair
and recovers the automorphism from its first factor. -/
theorem of_pair_iso {X Y : C} {s : TensorIdentityAut C}
    (e : (Center.ofBraided C).obj X ⊗ reverseBraided.obj Y ≅ s.centralUnit) :
    ∃ hx : IsTensorInvertible X, ofInvertible hx = s := by
  let u : X ⊗ Y ≅ 𝟙_ C := (Center.forget C).mapIso e
  have hx : IsTensorInvertible X := ⟨Y, ⟨u⟩, ⟨β_ Y X ≪≫ u⟩⟩
  have h := ((ofInvertible_hasCharacter hx).tensor (reverse_hasCharacter Y)).of_iso e
  rw [mul_one] at h
  let := (show IsTensorInvertible s.centralUnit.1 from isTensorInvertible_unit).isEquivalence_tensorLeft
  exact ⟨hx, h.unique s.centralUnit_hasCharacter⟩

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)

include k nd in
/-- In a nondegenerate category a transparent invertible object is the unit.
No characteristic or algebraic closedness assumption is needed for injectivity. -/
theorem monodromyHom_injective : Function.Injective (monodromyHom C) := by
  apply (injective_iff_map_eq_one _).mpr
  intro u hu
  let X := (fromSkeleton C).obj u.val
  let := FusionCategory.simpleUnit (C := C) k
  let : Simple X := (invertibleRepresentative u).simple
  let i := SimpleClass.of X
  have h := (monodromyHom_eq_one_iff u).mp hu
  have tr : braidedCentralizer (⊤ : ObjectProperty C) i.rep :=
    (braidedCentralizer (⊤ : ObjectProperty C)).prop_of_iso (SimpleClass.repOfIso X).symm h
  have eq := unitClass_of_isSumOfTensorUnits k i ((congrFun nd i.rep).mp tr)
  let e := (SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫
    fusionUnitClassRepIso k
  apply Units.ext
  exact (toSkeleton_fromSkeleton_obj u.val).symm.trans (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩)

variable [IsAlgClosed k]

include k nd in
/-- Every central simple factors as a positive and a negative lift of
simple objects. This is the object-level form of the center factorization. -/
theorem exists_pair_iso [IsFusionCategory k (Center C)] (A : Center C) [Simple A] :
    ∃ i j : SimpleClass C,
      Nonempty ((Center.ofBraided C).obj i.rep ⊗ reverseBraided.obj j.rep ≅ A) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨⟨i,j⟩, h⟩ := (Nondegenerate.braidedPairEquiv k nd).surjective (SimpleClass.of A)
  exact ⟨i,j,⟨(Nondegenerate.braidedPairLabelRepIso (K := k) nd i j).symm ≪≫
    eqToIso (congrArg SimpleClass.rep h) ≪≫ SimpleClass.repOfIso A⟩⟩

include k nd in
/-- Surjectivity only needs semisimplicity and finiteness of the center
in addition to the factorization hypotheses. -/
theorem monodromyHom_surjective_of_fusion [IsFusionCategory k (Center C)] :
    Function.Surjective (monodromyHom C) := by
  intro s
  let : Simple ((Center.forget C).obj s.centralUnit) := FusionCategory.simpleUnit (C := C) k
  let : Simple s.centralUnit := (Center.forget C).simple_of_simple_obj _
  obtain ⟨i,j,⟨e⟩⟩ := exists_pair_iso k nd s.centralUnit
  obtain ⟨hx, eq⟩ := of_pair_iso e
  exact ⟨_, (monodromyHom_apply hx).trans eq⟩

variable [CharZero k]

include k nd in
/-- In characteristic zero, monodromy realizes every tensor automorphism of `𝟭 C`. -/
theorem monodromyHom_surjective : Function.Surjective (monodromyHom C) := by
  let := fusionCategory_center k C
  exact monodromyHom_surjective_of_fusion k nd

/-- The group isomorphism `Inv(C) ≃ Aut⊗(𝟭 C)` for a nondegenerate braided fusion
category over an algebraically closed field of characteristic zero. -/
def monodromyEquiv : (Skeleton C)ˣ ≃* TensorIdentityAut C :=
  MulEquiv.ofBijective (monodromyHom C)
    ⟨monodromyHom_injective k nd, monodromyHom_surjective k nd⟩

/-- The isomorphism is determined by the double braiding on actual objects. -/
theorem monodromyEquiv_spec {X : C} (hx : IsTensorInvertible X) (Y : C) :
    X ◁ (monodromyEquiv k nd ((isTensorInvertible_iff_isUnit X).mp hx).unit).app Y =
      (doubleBraiding X Y).hom := by
  change X ◁ (monodromyHom C _).app Y = _
  rw [monodromyHom_apply hx, ofInvertible_spec]

end CatLib.TensorIdentityAut
