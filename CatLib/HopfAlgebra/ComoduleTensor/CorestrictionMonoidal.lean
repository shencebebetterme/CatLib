/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:53:31 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Corestriction
public import CatLib.HopfAlgebra.ComoduleTensor.Lift
public import CatLib.TensorCategory.Reconstruction.FiberEquivalence
public import Mathlib.RingTheory.Bialgebra.Equiv

/-! # Monoidal corestriction of right comodules along bialgebra maps -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal RightCoaction
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B]
  (f : A →ₐc[k] B)

/-- The same tensor coaction results from corestricting either before or after tensoring. -/
theorem RightCoaction.corestrict_tensor {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : RightCoaction k A V) (σ : RightCoaction k A W) :
    IsColinear ((ρ.corestrict f.toCoalgHom).tensor (σ.corestrict f.toCoalgHom))
      ((ρ.tensor σ).corestrict f.toCoalgHom) (LinearEquiv.refl k (V ⊗[k] W)).toLinearMap := by
  intro z
  rw [LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap]
  simp only [LinearMap.rTensor_id, LinearMap.id_apply]
  induction z with
  | tmul x y => exact (combine_lTensor f.toAlgHom (ρ.coact x) (σ.coact y)).symm
  | add z w hz hw => simp only [map_add, hz, hw]

theorem RightCoaction.corestrict_unit :
    IsColinear (RightCoaction.unit k B) ((RightCoaction.unit k A).corestrict f.toCoalgHom)
      (LinearEquiv.refl k k).toLinearMap := by
  intro x
  change (x ⊗ₜ[k] (1 : B)) = x ⊗ₜ[k] f 1
  rw [map_one]

namespace FiniteRightComodule
local notation "G" => corestrict f.toCoalgHom

set_option maxHeartbeats 900000

/-- The tensorator for corestriction is the identity on the underlying tensor product. -/
def corestrictTensorIso (X Y : FiniteRightComodule k A) :
    (G).obj X ⊗ (G).obj Y ≅ (G).obj (X ⊗ Y) :=
  isoOfColinear <| (tensorEquiv_colinear ((G).obj X) ((G).obj Y)).trans <|
    ((corestrictEquiv_colinear f.toCoalgHom X).congr
      (corestrictEquiv_colinear f.toCoalgHom Y)).trans <|
    (RightCoaction.corestrict_tensor f X.coaction Y.coaction).trans <|
    ((tensorEquiv_colinear X Y).symm.corestrict f.toCoalgHom).trans <|
    (corestrictEquiv_colinear f.toCoalgHom (tensor X Y)).symm

/-- Corestriction preserves the trivial comodule on the ground field. -/
def corestrictUnitIso : 𝟙_ (FiniteRightComodule k B) ≅ (G).obj (𝟙_ (FiniteRightComodule k A)) :=
  isoOfColinear <| unitEquiv_colinear.trans <|
    (RightCoaction.corestrict_unit f).trans <|
    ((unitEquiv_colinear (k := k) (H := A)).symm.corestrict f.toCoalgHom).trans <|
    (corestrictEquiv_colinear f.toCoalgHom (unit k A)).symm

theorem corestrictForgetIso_unit :
    ε (forget k B) ≫ (forget k B).map (corestrictUnitIso f).hom =
      ε (forget k A) ≫ (corestrictForgetIso f.toCoalgHom).hom.app (𝟙_ _) := by
  rfl

theorem corestrictForgetIso_tensor (X Y : FiniteRightComodule k A) :
    μ (forget k B) ((G).obj X) ((G).obj Y) ≫ (forget k B).map (corestrictTensorIso f X Y).hom =
      ((corestrictForgetIso f.toCoalgHom).inv.app X ⊗ₘ
        (corestrictForgetIso f.toCoalgHom).inv.app Y) ≫ μ (forget k A) X Y ≫
          (corestrictForgetIso f.toCoalgHom).hom.app (X ⊗ Y) := by
  rfl

/-- Corestriction along any bialgebra homomorphism is strong monoidal. -/
@[instance_reducible] def corestrictMonoidal : (G).Monoidal :=
  monoidalOfFiberIso (forget k A) G (forget k B) (corestrictForgetIso f.toCoalgHom)
    (corestrictUnitIso f) (corestrictTensorIso f) (corestrictForgetIso_unit f)
    (corestrictForgetIso_tensor f)

theorem corestrictForgetIso_isMonoidal :
    letI := corestrictMonoidal f
    (corestrictForgetIso f.toCoalgHom).hom.IsMonoidal :=
  isMonoidal_monoidalOfFiberIso (forget k A) G (forget k B) (corestrictForgetIso f.toCoalgHom)
    (corestrictUnitIso f) (corestrictTensorIso f) (corestrictForgetIso_unit f)
    (corestrictForgetIso_tensor f)

/-- EGNO 5.4.1. An isomorphism of bialgebras induces a linear tensor equivalence
of their finite-dimensional right comodule categories, preserving the fiber functors. -/
theorem corestrict_fiberEquivalent (k : Type u) {A B : Type u} [Field k]
    [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B] (e : A ≃ₐc[k] B) :
    FiberEquivalent k (forget k A) (forget k B) :=
  ⟨corestrictEquivalence e.toCoalgEquiv, corestrict_linear e.toCoalgEquiv.toCoalgHom,
    corestrictMonoidal e.toBialgHom, corestrictForgetIso e.toCoalgEquiv.toCoalgHom,
    corestrictForgetIso_isMonoidal e.toBialgHom⟩

end FiniteRightComodule
end CatLib
