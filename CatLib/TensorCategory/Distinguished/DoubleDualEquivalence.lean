/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:21:54 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPeriod
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Both double-dual functors as a monoidal equivalence

The tensor law for cancelling a left double dual followed by a right
double dual determines the inverse tensorator uniquely. This also gives
the cancellation in the other order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category FusionCenter Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Double right duality with the chosen double left dual as quasi-inverse. -/
def doubleDualEquivalence : C ≌ C where
  functor := doubleDual C
  inverse := doubleLeftDual C
  unitIso := NatIso.ofComponents (fun X => (doubleDual C).preimageIso
    ((cancelDouble C).app ((doubleDual C).obj X))) fun {X Y} f => by
      apply (doubleDual C).map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom,
        Functor.map_preimage]
      exact (cancelDouble C).hom.naturality ((doubleDual C).map f)
  counitIso := (cancelDouble C).symm
  functor_unitIso_comp X := by
    simp only [NatIso.ofComponents_hom_app, Functor.preimageIso_hom, Functor.map_preimage,
      Iso.symm_hom]
    exact Iso.hom_inv_id_app (cancelDouble C) ((doubleDual C).obj X)

private theorem unit_tensor {A : Type*} [Category* A] [MonoidalCategory A] (v : A ≌ A)
    [v.functor.Monoidal] [v.inverse.Monoidal] [v.IsMonoidal] (X Y : A) :
    v.unitIso.hom.app (X ⊗ Y) = (v.unitIso.hom.app X ⊗ₘ v.unitIso.hom.app Y) ≫
      μ v.inverse _ _ ≫ v.inverse.map (μ v.functor X Y) := by
  have h := v.unitIso_hom_app_tensor_comp_inverse_map_δ_functor X Y
  erw [← cancel_mono (v.inverse.map (μ v.functor X Y)), assoc, ← Functor.map_comp,
    Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id, comp_id, assoc] at h
  exact h

local notation "r" => rightTensorator C
local notation "l" => leftTensorator C
local instance : (doubleDualEquivalence C).functor.Monoidal := rightCoherent.monoidal doubleDualUnit
local instance : (doubleDualEquivalence C).inverse.Monoidal := (doubleDualEquivalence C).inverseMonoidal

/-- The tensorator of the inverse equivalence agrees with the explicit
one defined by taking two left mates. -/
theorem doubleDualEquivalence_inverse_μ (X Y : C) :
    μ (doubleDualEquivalence C).inverse X Y = (l X Y).hom := by
  have h := unit_tensor (doubleDualEquivalence C).symm X Y
  let v := doubleDualEquivalence C
  letI : v.functor.Monoidal := rightCoherent.monoidal doubleDualUnit
  apply (doubleDualEquivalence C).functor.map_injective
  apply (cancel_epi (μ v.functor (v.inverse.obj X) (v.inverse.obj Y))).mp
  apply (cancel_epi (v.counitIso.inv.app X ⊗ₘ v.counitIso.inv.app Y)).mp
  erw [← h]
  exact cancelDouble_tensor X Y

/-- The tensor diagram for the unit, with both canonical double-dual tensorators. -/
def cancelRightDouble :
    TensorComparison (powerTensor r 0) (composite r l) where
  iso := (doubleDualEquivalence C).unitIso
  tensor X Y := by
    have h := unit_tensor (doubleDualEquivalence C) X Y
    rw [doubleDualEquivalence_inverse_μ] at h
    change 𝟙 _ ≫ _ = _
    rw [id_comp]
    exact h

/-- Strong monoidal structure on the chosen double left dual. -/
@[instance_reducible] def leftMonoidal : (doubleLeftDual C).Monoidal :=
  (doubleDualEquivalence C).inverseMonoidal

theorem leftMonoidal_μ (X Y : C) :
    letI := leftMonoidal C
    μ (doubleLeftDual C) X Y = (l X Y).hom :=
  doubleDualEquivalence_inverse_μ C X Y

end CatLib.Radford
