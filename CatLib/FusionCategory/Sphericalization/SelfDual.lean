/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.FourthDual
public import CatLib.TensorCategory.Sphericalization.SphericalUnit
public import CatLib.TensorCategory.Sphericalization.SignedTrace
public import CatLib.TensorCategory.Pivotal.SelfDualLifts
public import CatLib.TensorCategory.Sphericalization.SphericalCoverMonoidal
public import CatLib.TensorCategory.Sphericalization.SphericalCoverDimensions

/-! # Fourth duality and signed fusion spaces for self-dual simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- Self-duality of the simple classes is the only duality hypothesis. -/
def SelfDualSimples (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C] : Prop :=
  ∀ i : SimpleClass C, Nonempty (i.rep ≅ i.repᘁ)

variable (sd : SelfDualSimples C)

include sd in
/-- Finite sums of self-dual simple representatives are self-dual. -/
theorem objectSelfDual (X : C) : Nonempty (X ≅ Xᘁ) := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let V (i : Fin n) := (v i).rep
  exact ⟨e ≪≫ biproduct.mapIso (fun i => (sd (v i)).some) ≪≫
    (rightDualBiproductIso V).symm ≪≫ dualIso e⟩

include sd in
theorem exists_comparison :
    ∃ p : 𝟭 C ≅ doubleDual C, ∀ (X : C) [Simple X] (e : X ≅ Xᘁ),
      p.hom.app X = (selfDualLift e).hom := by
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples ℂ (F := doubleDual C)
    (fun i => selfDualLift (sd i).some)
  refine ⟨p, fun X _ e => ?_⟩
  let i := SimpleClass.of X
  let g := SimpleClass.repOfIso X
  apply (cancel_epi g.hom).mp
  have hn : g.hom ≫ p.hom.app X = p.hom.app i.rep ≫ (doubleDual C).map g.hom := p.hom.naturality g.hom
  rw [hn, hp i, selfDualLift_unique (sd i).some (transportSelfDuality g e)]
  exact (selfDualLift_transport g e).symm

/-- The natural double-dual comparison distinguished by the simple self-dualities. -/
def comparison : 𝟭 C ≅ doubleDual C := (exists_comparison sd).choose

theorem comparison_simple (X : C) [Simple X] (e : X ≅ Xᘁ) :
    (comparison sd).hom.app X = (selfDualLift e).hom := (exists_comparison sd).choose_spec X e

/-- The canonical normalized lift of an arbitrary object. -/
def lift (X : C) : NormalizedLift X ((SphericalCover.fourthSquare (comparison sd)).app X) :=
  ⟨(comparison sd).app X, (SphericalCover.fourthSquare_hom _ _).symm⟩

theorem lift_unit : (lift sd (𝟙_ C)).1.hom = (doubleDualUnit (C := C)).hom := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact comparison_simple sd _ (unitRightDual (C := C)).symm

private theorem balanced (i : SimpleClass C) :
    leftQuantumTrace ((comparison sd).app i.rep).hom =
      leftQuantumTrace (rightAdjointMate ((comparison sd).app i.rep).inv) := by
  let e := (sd i).some
  have eq : (comparison sd).app i.rep = selfDualLift e := Iso.ext (comparison_simple sd i.rep e)
  rw [eq]
  exact (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm.injective (selfDualLift_dimension e)

/-- The square of the canonical comparison is monoidal in every complex
fusion category whose simple objects are self-dual. -/
theorem fourthDual_monoidal : FourthDualTensorCompatible (SphericalCover.fourthSquare (comparison sd)) :=
  fourthSquare_tensorCompatible_of_balanced_simples ℂ (comparison sd) (balanced sd)

/-- The signed cover, before choosing a pivot on the base. -/
abbrev Cover := SphericalCover (SphericalCover.fourthSquare (comparison sd))

@[instance_reducible] def monoidal : MonoidalCategory (Cover sd) :=
  SphericalCover.coverMonoidal (fourthDual_monoidal sd) (lift sd (𝟙_ C)) (Iso.ext (lift_unit sd))

@[instance_reducible] def abelian : Abelian (Cover sd) := SphericalCover.coverAbelian (comparison sd)

attribute [local instance] monoidal abelian

/-- Forgetting the sign is strong monoidal with identity structural maps. -/
@[instance_reducible] def forgetMonoidal :
    (SphericalCover.forget (SphericalCover.fourthSquare (comparison sd))).Monoidal :=
  SphericalCover.forgetMonoidal (fourthDual_monoidal sd) (lift sd (𝟙_ C)) (Iso.ext (lift_unit sd))

/-- Each simple class gives exactly two signed simple classes upstairs. -/
def simpleClasses : Bool × SimpleClass C ≃ SimpleClass (Cover sd) := by
  let : Abelian (SphericalCover (SphericalCover.fourthSquare (comparison sd))) := abelian sd
  exact SphericalCover.signedSimpleEquiv (comparison sd)

/-- The self-duality cup lies in the positive unit channel for the square
of each positively lifted simple. -/
theorem positive_unit_cup (i : SimpleClass C) :
    ∃ f : 𝟙_ C ⟶ i.rep ⊗ i.rep, f ≠ 0 ∧
      f ≫ ((lift sd i.rep).tensor (fourthDual_monoidal sd) (lift sd i.rep)).1.hom =
        (lift sd (𝟙_ C)).1.hom ≫ (doubleDual C).map f := by
  let e := (sd i).some
  refine ⟨selfDualCup e, FusionCenter.selfDualCup_ne_zero ℂ e, ?_⟩
  change selfDualCup e ≫ ((comparison sd).hom.app i.rep ⊗ₘ (comparison sd).hom.app i.rep) ≫
    (doubleDualTensor i.rep i.rep).hom = (lift sd (𝟙_ C)).1.hom ≫ _
  rw [comparison_simple sd i.rep e, lift_unit]
  exact selfDualCup_intertwines e

/-- Multiplicity of one sign in a simple fusion space. -/
def signMultiplicity (b : Bool) (i j l : SimpleClass C) : ℕ :=
  Module.finrank ℂ ((channelOperator (lift sd l.rep)
    ((lift sd i.rep).tensor (fourthDual_monoidal sd) (lift sd j.rep))).eigenspace (SphericalCover.signScalar b))

/-- The multiplicities in the two signs add to the original fusion coefficient. -/
theorem signMultiplicity_add (i j l : SimpleClass C) :
    signMultiplicity sd false i j l + signMultiplicity sd true i j l =
      fusionMultiplicity ℂ i.rep j.rep l.rep := by
  exact signed_multiplicities_add (lift sd l.rep) ((lift sd i.rep).tensor (fourthDual_monoidal sd) (lift sd j.rep))

/-- The signed fusion coefficients act on the scalar dimensions of the canonical
simple lifts. This identity precedes the existence of a pivot on the base. -/
theorem dimension_product [Fintype (SimpleClass C)] (i j : SimpleClass C) :
    quantumDimension ℂ (lift sd i.rep).1.hom * quantumDimension ℂ (lift sd j.rep).1.hom =
      ∑ l : SimpleClass C, ((signMultiplicity sd false i j l : ℂ) - signMultiplicity sd true i j l) *
        quantumDimension ℂ (lift sd l.rep).1.hom :=
  (quantumDimension_tensor ℂ (lift sd i.rep).1.hom (lift sd j.rep).1.hom).symm.trans
    (quantumDimension_eq_signed_sum (fun l => lift sd l.rep)
      ((lift sd i.rep).tensor (fourthDual_monoidal sd) (lift sd j.rep)))

end CatLib.SelfDualSphericalization
