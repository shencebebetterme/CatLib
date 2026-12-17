/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:04:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Double right duality under one-sided rigidity

EGNO 4.2.10 uses the double of the book's left dual. This is CatLib's
`doubleDual`, built from Mathlib's right adjoint mates. Neither its full
faithfulness nor its exactness requires the other choice of duals.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Transpose twice across the two given pairings. In particular, this bijection on
morphisms does not require chosen duals on all objects. -/
def rightAdjointMateEquiv (X Y : C) [HasRightDual X] [HasRightDual Y] :
    (X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ) :=
  (λ_ X).homFromEquiv.symm.trans <|
    (tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y).trans <|
      (tensorLeftHomEquiv (𝟙_ C) Y (Yᘁ) (Xᘁ)).symm.trans (ρ_ (Yᘁ)).homFromEquiv

@[simp] theorem rightAdjointMateEquiv_apply {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) : rightAdjointMateEquiv X Y f = fᘁ := by
  have cup : tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y ((λ_ X).hom ≫ f) = η_ X (Xᘁ) ≫ f ▷ Xᘁ := by
    apply (tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y).symm.injective
    simp
  change (ρ_ (Yᘁ)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) Y (Yᘁ) (Xᘁ)).symm
    (tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y ((λ_ X).hom ≫ f)) = _
  rw [cup, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.inv_hom_id_assoc]

end

section
variable (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Applying the bijective mate correspondence twice gives full faithfulness. -/
def doubleDualFullyFaithful : (doubleDual C).FullyFaithful where
  preimage {X Y} f := (rightAdjointMateEquiv X Y).symm
    ((rightAdjointMateEquiv (Yᘁ) (Xᘁ)).symm f)
  map_preimage {X Y} f := by
    change rightAdjointMate (rightAdjointMate _) = _
    rw [← rightAdjointMateEquiv_apply, ← rightAdjointMateEquiv_apply, Equiv.apply_symm_apply]
    exact (rightAdjointMateEquiv (Yᘁ) (Xᘁ)).apply_symm_apply f
  preimage_map {X Y} f := by
    simp only [doubleDual, ← rightAdjointMateEquiv_apply, Equiv.symm_apply_apply]

instance : (doubleDual C).Full := (doubleDualFullyFaithful C).full

instance : (doubleDual C).Faithful := (doubleDualFullyFaithful C).faithful

/-- If every `Y` is isomorphic to `X**`, then `X*` is a left dual of `Y`.
In EGNO's notation this supplies the missing right duals. -/
@[instance_reducible]
def leftRigidCategoryOfDoubleDualEssSurj [(doubleDual C).EssSurj] : LeftRigidCategory C where
  leftDual Y :=
    let X := (doubleDual C).objPreimage Y
    { leftDual := Xᘁ
      exact := @exactPairingCongrRight C _ _ (Xᘁ) Y ((Xᘁ : C)ᘁ)
        (RightRigidCategory.rightDual (Xᘁ : C)).exact ((doubleDual C).objObjPreimageIso Y).symm }

end

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] [RightRigidCategory C]
include k

/-- Applying EGNO 4.2.9 twice preserves the order of the short exact sequence. -/
theorem doubleDual_shortExact (S : ShortComplex C) (hs : S.ShortExact) :
    (S.map (doubleDual C)).ShortExact :=
  rightDual_shortExact k _ (rightDual_shortExact k S hs)

theorem doubleDual_preservesFiniteColimits : PreservesFiniteColimits (doubleDual C) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun S hs =>
    ⟨(doubleDual_shortExact k C S hs).exact, (doubleDual_shortExact k C S hs).epi_g⟩

theorem doubleDual_preservesFiniteLimits : PreservesFiniteLimits (doubleDual C) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr fun S hs =>
    ⟨(doubleDual_shortExact k C S hs).exact, (doubleDual_shortExact k C S hs).mono_f⟩

end
end CatLib
