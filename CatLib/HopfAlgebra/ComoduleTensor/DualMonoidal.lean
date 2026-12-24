/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:38:34 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.DualTensor
public import CatLib.HopfAlgebra.ComoduleTensor.Lift

/-! # The monoidal equivalence between finite comodules and dual representations
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Category Limits MonoidalCategory
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open WithConv QuantumDouble finiteRational
attribute [local instance] dualHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "C" => FiniteRightComodule k H
local notation "E" => representationEquivalence k H

/-- The comparison on tensor products intertwines the diagonal actions. -/
theorem dual_tensor (X Y : FiniteRightComodule k H) (f : D) (t : X.obj ⊗[k] Y.obj) :
    (tensorEquiv X Y).symm
      ((FiniteModuleRep.tensor ((E).functor.obj X) ((E).functor.obj Y)).ρ f t) =
      ((E).functor.obj (X ⊗ Y)).ρ f ((tensorEquiv X Y).symm t) := by
  induction t with
  | tmul x y =>
    rw [action_tensor, dual_action]
    change _ = contract _ _ ((tensor X Y).coaction.coact _)
    rw [tensor_coact, contract_rTensor]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem dual_unit (f : D) (r : k) :
    (unitEquiv k H).symm ((FiniteModuleRep.unit k (D)).ρ f r) =
      ((E).functor.obj (𝟙_ (C))).ρ f ((unitEquiv k H).symm r) := by
  rw [dual_action]
  change (unitEquiv k H).symm (f.ofConv 1 • r) = contract _ _ ((unit k H).coaction.coact _)
  rw [unit_coact, contract_tmul, map_smul]

def dualTensorIso (X Y : FiniteRightComodule k H) :
    (E).functor.obj X ⊗ (E).functor.obj Y ≅ (E).functor.obj (X ⊗ Y) :=
  FiniteModuleRep.isoMk (tensorEquiv X Y).symm.toModuleIso (dual_tensor k H X Y)

def dualUnitIso : 𝟙_ (FiniteModuleRep k (D)) ≅ (E).functor.obj (𝟙_ (C)) :=
  FiniteModuleRep.isoMk (unitEquiv k H).symm.toModuleIso (dual_unit k H)

/-- The linear equivalence respects the given tensor products. -/
instance : (representationEquivalence k H).functor.Monoidal :=
  monoidalOfFiberIso (forget k H) (E).functor (FiniteModuleRep.forget k (D))
    (Iso.refl _) (dualUnitIso k H) (dualTensorIso k H) (by rfl)
    (by
      intro X Y
      change 𝟙 _ ≫ _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _
      rw [id_tensorHom_id, id_comp, id_comp, comp_id]
      rfl)

instance : (representationEquivalence k H).inverse.Monoidal := (E).inverseMonoidal

instance representationEquivalence_isMonoidal : (representationEquivalence k H).IsMonoidal := by
  let := (E).inverseMonoidal
  infer_instance

end CatLib.FiniteRightComodule
