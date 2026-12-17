/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:54:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnProduct
public import CatLib.FusionCategory.Frobenius.DegreeOne
public import CatLib.FusionCategory.Frobenius.LocalPairing

/-! # The local isomorphism on columns in Lemma 2.4

Pull the actual multiplication pairing back along the map on degree-one
generators. If these generators give the fiber and the fiber pairing is
perfect, the degree-one map is invertible over the local ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory LocalPairing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) {U V : C} (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]
    (t : 𝟙_ C ⟶ U ⊗ V)

local notation "R" => InvariantAlgebra X

/-- The multiplication pairing on the multiplicity spaces of the fiber. -/
def pairingAt : ColumnFiber X U m →ₗ[R ⧸ m] ColumnFiber X V m →ₗ[R ⧸ m] (R ⧸ m) :=
  pairBaseChange (R ⧸ m) (columnPairing X t)

theorem pairingAt_apply (f : ColumnModule X U) (g : ColumnModule X V) :
    residueEquiv X m (pairingAt X m t (toColumnFiber X U m f) (toColumnFiber X V m g)) =
      evaluation X m (precomp X t (columnProduct X U V f g)) := by
  change residueEquiv X m (pairBaseChange (R ⧸ m) (columnPairing X t)
    (1 ⊗ₜ[R] f) (1 ⊗ₜ[R] g)) = _
  rw [pairBaseChange_one]
  rfl

/-- On generators, the fiber pairing evaluates an invariant of degree two. -/
theorem pairingAt_generator (f : U ⟶ X) (g : V ⟶ X) :
    residueEquiv X m (pairingAt X m t (fiberGenerator X U m f) (fiberGenerator X V m g)) =
      evaluation X m (DirectSum.of (invariants X) 2 (t ≫
        ((f ≫ (degreeOneIso X).inv) ⊗ₘ (g ≫ (degreeOneIso X).inv)) ≫ mul X 1 1)) := by
  change residueEquiv X m (pairingAt X m t
    (toColumnFiber X U m (generatorColumn X U f)) (toColumnFiber X V m (generatorColumn X V g))) = _
  rw [pairingAt_apply]
  exact congrArg (evaluation X m) (columnPairing_of X t
    (a := 1) (b := 1) (f ≫ (degreeOneIso X).inv) (g ≫ (degreeOneIso X).inv))

/-- The paired multiplicity blocks need not be equal. In the duality case
one takes `V` dual to `U` and `t` the corresponding coevaluation. -/
theorem localized_bijective_degreeOne (hu : Function.Bijective (fiberGenerator X U m))
    (hv : Function.Bijective (fiberGenerator X V m)) (hp : (pairingAt X m t).IsPerfPair) :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne X U)) := by
  let := finite_columns_complex X U
  exact localized_bijective (degreeOne X U) (degreeOne X V) m (columnPairing X t)
    ((degreeOne_fiber_bijective X U m).mpr hu) ((degreeOne_fiber_bijective X V m).mpr hv) hp

end CatLib.Frobenius.BraidCoinvariants
