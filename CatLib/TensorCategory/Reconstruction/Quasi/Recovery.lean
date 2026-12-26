/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:40:58 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Fiber
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.QuasiGaugeTransport
public import CatLib.HopfAlgebra.QuasiRep.RingCategory
public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra

/-! # Recovery of a quasi-bialgebra from its representations (EGNO 5.12.7)

The regular representation identifies the original algebra with the natural
endomorphisms of the forgetful functor. The actions on the unit, tensor products
and triple tensor products recover ε, Δ and Φ. The resulting gauge equivalence
is strict, with trivial twist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v

namespace FiniteModuleRep
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]

/-- The regular representation calculation in arbitrary algebra universes.
Restrict scalars along a small representative without changing the fibers. -/
def endAlgEquivOfLarge : H ≃ₐ[k] End (forget k H) := by
  letI := Module.Finite.small.{u} k H
  let e : Shrink.{u} H ≃ₐ[k] H := Shrink.algEquiv k H
  exact e.symm.trans <| (endAlgEquiv k (Shrink.{u} H)).trans <|
    endAlgEquivOfPrecomp k (restrictEquivalence k e) (forget k (Shrink.{u} H))

@[simp] theorem endAlgEquivOfLarge_apply (a : H) (X : FiniteModuleRep k H) (x : X.V) :
    ((endAlgEquivOfLarge k H a).asHom.app X).hom x = X.ρ a x := by
  let := Module.Finite.small.{u} k H
  let e : Shrink.{u} H ≃ₐ[k] H := Shrink.algEquiv k H
  change X.ρ (e (e.symm a)) x = X.ρ a x
  rw [e.apply_symm_apply]

theorem endEvaluation_comp_endAlgEquivOfLarge (X : FiniteModuleRep k H) (x : X.V) :
    (endEvaluation (forget k H) X x) ∘ₗ (endAlgEquivOfLarge k H).toLinearMap = X.eval x :=
  LinearMap.ext fun a => endAlgEquivOfLarge_apply k H a X x

end FiniteModuleRep

namespace QuasiBialgebra
open FiniteModuleRep FiberEnd
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    (Q : QuasiBialgebra k H)

local notation "U" => forget k H
local notation "e" => endAlgEquivOfLarge k H

/-- The action on the one-dimensional unit recovers the counit. -/
theorem recover_counit (a : H) :
    letI := Q.monoidalCategory
    quasiCounit k U Q.quasiFiberStructure (e a) = Q.counit a := by
  let := Q.monoidalCategory
  change (((e) a).asHom.app Q.unit).hom (1 : k) = _
  rw [endAlgEquivOfLarge_apply, Q.unit_ρ_apply, mul_one]

/-- The action on tensor products recovers the coproduct. -/
theorem recover_delta (a : H) :
    letI := Q.monoidalCategory
    letI := finiteAbelianOfLarge k H
    TensorProduct.map (e).toLinearMap (e).toLinearMap (Q.delta a) =
      quasiComul k U Q.quasiFiberStructure (e a) := by
  let := Q.monoidalCategory
  let := finiteAbelianOfLarge k H
  refine tensor₂_ext k U fun X Y x y => ?_
  rw [quasiComul_apply, TensorProduct.map_map, endEvaluation_comp_endAlgEquivOfLarge,
    endEvaluation_comp_endAlgEquivOfLarge]
  exact (Q.tensor_ρ_apply_tmul X Y a x y).symm.trans
    (endAlgEquivOfLarge_apply k H a (Q.tensor X Y) (x ⊗ₜ[k] y)).symm

/-- The formula (5.25) for the associator recovers the original three-tensor. -/
theorem recover_associator :
    letI := Q.monoidalCategory
    letI := finiteAbelianOfLarge k H
    TensorProduct.map (e).toLinearMap (TensorProduct.map (e).toLinearMap (e).toLinearMap)
      Q.associator.val = (quasiAssociator k U Q.quasiFiberStructure).val := by
  let := Q.monoidalCategory
  let := finiteAbelianOfLarge k H
  refine tensor_ext k U fun X Y Z x y z => ?_
  rw [quasiAssociator_apply, TensorProduct.map_map, ← TensorProduct.map_comp,
    endEvaluation_comp_endAlgEquivOfLarge, endEvaluation_comp_endAlgEquivOfLarge,
    endEvaluation_comp_endAlgEquivOfLarge]
  refine (Q.associatorIso_hom_apply X Y Z x y z).symm.trans ?_
  change _ = ((α_ X.V Y.V Z.V).inv ≫
    (𝟙 (X.V ⊗ Y.V) ▷ Z.V ≫ 𝟙 _) ≫ (Q.associatorIso X Y Z).hom.hom ≫
    𝟙 _ ≫ X.V ◁ 𝟙 (Y.V ⊗ Z.V)).hom (x ⊗ₜ[k] (y ⊗ₜ[k] z))
  erw [MonoidalCategory.whiskerLeft_id X.V (Y.V ⊗ Z.V), MonoidalCategory.id_whiskerRight]
  rfl

/-- Reconstruction in the regular representation coordinates is strict. -/
def recoverStrict :
    letI := Q.monoidalCategory
    letI := finiteAbelianOfLarge k H
    Q.StrictIso (quasiBialgebra k U Q.quasiFiberStructure Q.quasiFiberStructure_isNormalized) := by
  letI := Q.monoidalCategory
  letI := finiteAbelianOfLarge k H
  exact ⟨e, Q.recover_counit, Q.recover_delta, Q.recover_associator⟩

/-- EGNO 5.12.7. Recovery uses the regular representation isomorphism and the identity twist. -/
def recover :
    letI := Q.monoidalCategory
    letI := finiteAbelianOfLarge k H
    Q.GaugeEquiv (quasiBialgebra k U Q.quasiFiberStructure Q.quasiFiberStructure_isNormalized) := by
  letI := Q.monoidalCategory
  letI := finiteAbelianOfLarge k H
  let i := Q.recoverStrict
  exact GaugeEquiv.ofAlgEquiv Q _ i.e i.counit i.delta i.associator

end QuasiBialgebra
end CatLib
