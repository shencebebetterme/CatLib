/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:33 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumExtensions
public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.TensorCategory.RibbonEquivalence

/-! # The induced ribbon structure on the standard quantum trace quotient

The Weyl equivalence carries the chosen twist to the SU(2) Casimir twist.
As with the induced braiding, this construction uses the strong monoidal
comparison and requires no identification with an R-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl.Principal
open CategoryTheory MonoidalCategory SlTwo FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (ℓ : ℕ) [NeZero ℓ]
local notation "Q" => Tilting.Quotient (principal ℓ)
local notation "E" => LinearBraidedEquivalence.equiv (braidedEquivalence ℓ)
local notation "R" => RibbonCategory.ribbon (C := SU2 ℓ)

/-- The ribbon structure for the braiding induced by the Weyl comparison. -/
def ribbon : RibbonStructure Q := (R).pullback (E).functor

@[simp] theorem map_twist (X : Q) :
    (su2 (principal_primitive ℓ)).functor.map ((ribbon ℓ).θ.hom.app X) =
      (R).θ.hom.app ((su2 (principal_primitive ℓ)).functor.obj X) :=
  (R).map_pullback (E).functor X

theorem ribbon_equivalent : TensorCategory.IsRibbonEquivalent ℂ (ribbon ℓ).θ (R).θ :=
  ⟨(ribbon ℓ).isRibbonTwist, (R).isRibbonTwist, (E).functor, inferInstance,
    IsFaithfulExactLinear.of_isEquivalence _, inferInstance, map_twist ℓ⟩

theorem isModular : (ribbon ℓ).IsModular ℂ :=
  Frobenius.modular_pullback ℂ (E) (R)
    ((R).isMugerNondegenerate_of_isModular ℂ (SU2.data ℓ).modular)

scoped instance modular : ModularFusionCategory ℂ Q := by
  letI := BraidedFusionCategory.ofExisting ℂ Q
  letI := PremodularCategory.ofRibbon ℂ (ribbon ℓ)
  exact ModularFusionCategory.ofModular ℂ (isModular ℓ)

theorem positive : PositiveRibbon (ribbon ℓ) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, ribbon, Frobenius.trace_pullback,
    (E).functor.map_id, (SU2.standard_positive ℓ).dimension_eq_fpDim,
    fusionFPDim_map ℂ (E).functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
      (Functor.Monoidal.εIso _).symm]

/-- On the Weyl object of highest weight i the twist acts by the Casimir phase. -/
theorem twist_simpleObject (i : SlTwo.Weight ℓ) :
    (ribbon ℓ).θ.hom.app (simpleObject (principal_primitive ℓ) i) =
      SlTwo.twist ℓ i • 𝟙 _ := by
  apply (su2 (principal_primitive ℓ)).functor.map_injective
  rw [map_twist, Functor.map_smul, (su2 (principal_primitive ℓ)).functor.map_id]
  exact scalarTwist_iso (R) (lineIso (principal_primitive ℓ) i) (SU2.twist_line ℓ i)

theorem twist_etale {A : Q} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    (ribbon ℓ).θ.hom.app A = 𝟙 A :=
  (positive ℓ).twist_eq_id ha

theorem E8.twist : (ribbon 28).θ.hom.app E8.algebra.X = 𝟙 E8.algebra.X :=
  twist_etale 28 E8.etale

end CatLib.QuantumSL2.Weyl.Principal
