/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:34:23 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Equivalence
public import CatLib.TensorCategory.DavydovYetter.Hopf.Tensor
public import CatLib.HopfAlgebra.ComoduleTensor.Lift

/-! # The tensor equivalence of FGS Lemma 5.1
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)

local notation "E" => toCenter k H

/-- The unit comparison lies over the identification with the ground field. -/
def unitIso : 𝟙_ (Z) ≅ (E).obj (𝟙_ (M)) :=
  RelativeCenter.isoMk (InducedCategory.isoMk (unitEquiv k (Coopposite H)).symm.toModuleIso)
    ((comm_iff k H _).mpr (by
      intro x
      rw [coefficient_unit]
      exact (unit_leftCoact k H x).symm.trans
        (coefficient_central k H (𝟙_ (M)) _).symm))

/-- The tensor comparison lies over the canonical vector space isomorphism. -/
def tensorComparison (V W : FiniteRightComodule k (Coopposite H)) :
    (E).obj V ⊗ (E).obj W ≅ (E).obj (V ⊗ W) :=
  RelativeCenter.isoMk (InducedCategory.isoMk (tensorEquiv V W).symm.toModuleIso)
    ((comm_iff k H _).mpr (by
      intro t
      change V.obj ⊗[k] W.obj at t
      induction t with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul v w =>
        rw [coefficient_tensor]
        have e : LeftCoaction.combine (coefficient k H (central k H V) v)
            (coefficient k H (central k H W) w) =
            LeftCoaction.combine (V.leftCoaction.coact v) (W.leftCoaction.coact w) :=
          congrArg₂ (fun a b => LeftCoaction.combine a b)
            (coefficient_central k H V v) (coefficient_central k H W w)
        exact (congrArg ((tensorEquiv V W).symm.toLinearMap.lTensor H) e).trans
          ((tensor_leftCoact V W v w).symm.trans
            (coefficient_central k H (V ⊗ W) _).symm)))

/-- The fiber functors are identified before lifting the monoidal structure. -/
def fiberIso : FiniteRightComodule.forget k (Coopposite H) ≅
    (E) ⋙ RelativeCenter.forget (U) ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k) :=
  Iso.refl _

/-- Strong monoidality for the existing tensor products on both sides. -/
instance : (toCenter k H).Monoidal :=
  monoidalOfFiberIso (FiniteRightComodule.forget k (Coopposite H)) (E)
    (RelativeCenter.forget (U) ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
    (fiberIso k H) (unitIso k H) (tensorComparison k H) (by rfl)
    (by
      intro V W
      change 𝟙 _ ≫ _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _
      rw [id_tensorHom_id, id_comp, id_comp, comp_id]
      rfl)

instance : (equivalence k H).functor.Monoidal := inferInstanceAs (E).Monoidal
instance : (equivalence k H).functor.Linear k := inferInstanceAs ((E).Linear k)
instance : (equivalence k H).functor.Additive := inferInstanceAs (E).Additive
instance : (equivalence k H).inverse.Monoidal := (equivalence k H).inverseMonoidal

/-- Both comparison natural isomorphisms are monoidal. -/
instance equivalence_isMonoidal : (equivalence k H).IsMonoidal := by
  let := (equivalence k H).inverseMonoidal
  infer_instance

end CatLib.DavydovYetter.Hopf
