/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:15:01 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterRigid
public import CatLib.FusionCategory.Sphericalization.QuarterEquivalence
public import CatLib.FusionCategory.Equivalence

/-! # Fusion structure and rank of the order-four pivotal cover

Semisimplicity follows from the equivalence with two successive sign
constructions. The tensor unit, scalar action and duality are computed
using the faithful forgetful functor to the original fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarterCover
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The two signed labels for the first application of the spherical cover. -/
def signedLabels : Bool × SimpleClass C ≃ SimpleClass (BalancedCover.Cover C) := by
  let j := BalancedCover.comparison (C := C)
  letI : Abelian (SphericalCover (SphericalCover.fourthSquare j)) := BalancedCover.abelian C
  exact SphericalCover.signedSimpleEquiv j

/-- Two signs over each simple label the simple objects of the order-four cover. -/
def simpleEquiv : Bool × Bool × SimpleClass C ≃ SimpleClass (Cover C) := by
  letI := SimpleClass.fintype ℂ (BalancedCover.Cover C)
  exact (Equiv.prodCongr (Equiv.refl Bool) (signedLabels C)).trans
    ((signedLabels (BalancedCover.Cover C)).trans (SimpleClass.equivOfEquivalence (equivalence C)))

/-- The rank of the order-four cover is four times the rank downstairs. -/
theorem rank : Nat.card (SimpleClass (Cover C)) = 4 * Nat.card (SimpleClass C) := by
  rw [← Nat.card_congr (simpleEquiv C), Nat.card_prod, Nat.card_prod, ← mul_assoc]
  simp

instance abelian : Abelian (Cover C) := by
  letI := SimpleClass.fintype ℂ (BalancedCover.Cover C)
  let e := (equivalence C).symm
  letI : HasFiniteProducts (Cover C) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

instance : MonoidalPreadditive (Cover C) := monoidalPreadditive_of_faithful (forget C)

/-- The pivotal cover with fourth-order phases is semisimple and has finitely
many simple objects. Its ambient tensor unit has only scalar endomorphisms. -/
instance isFusion : IsFusionCategory ℂ (Cover C) := by
  let := SimpleClass.fintype ℂ (BalancedCover.Cover C)
  let e := (equivalence C).symm
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have ss := isFiniteSemisimple_of_equivalence e (IsMultifusionCategory.semisimple (k := ℂ))
  let : Finite (SimpleClass (Cover C)) := Finite.of_equiv _ (simpleEquiv C)
  let : LocallyFinite ℂ (Cover C) := {
    hom_finite X Y := FiniteDimensional.of_injective
      ((forget C).mapLinearMap ℂ) (forget C).map_injective
    finite_length X := (ss X).hasFiniteLength }
  let : MonoidalLinear ℂ (Cover C) := MonoidalLinear.ofFaithful ℂ (forget C)
  let : IsMultitensorCategory ℂ (Cover C) := {}
  apply IsFusionCategory.ofSemisimple ℂ _ ss
  let U := 𝟙_ (Cover C)
  have scalar (r : ℂ) : ((algebraMap ℂ (End U) r).asHom).1 =
      (algebraMap ℂ (End (𝟙_ C)) r).asHom := rfl
  have hb := IsTensorCategory.unit_scalars (k := ℂ) (C := C)
  constructor
  · intro r s hrs
    apply hb.injective
    exact End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.1) hrs).trans (scalar s)))
  · intro f
    obtain ⟨r, hr⟩ := hb.surjective (End.of f.asHom.1)
    exact ⟨r, End.ext (Subtype.ext ((scalar r).trans (congrArg End.asHom hr)))⟩

instance fusion : FusionCategory ℂ (Cover C) := FusionCategory.ofExisting ℂ _

/-- The tautological pivotal dimension is the quantum trace of the chosen lift. -/
theorem pivotal_dimension (X : Cover C) :
    pivotalDimension ℂ (pivotal C) X = quantumDimension ℂ X.lift.hom := by
  let e := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let E := TensorCategory.unitEndEquiv (C := Cover C) (k := ℂ)
  have val (z : ℂ) : (E z).asHom.1 = (e z).asHom := rfl
  change E.symm ((pivotal C).dim X) = e.symm (leftQuantumTrace X.lift.hom)
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  rw [← val, AlgEquiv.apply_symm_apply]
  rfl

end CatLib.QuarterCover
