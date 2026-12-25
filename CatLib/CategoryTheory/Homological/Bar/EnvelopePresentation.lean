/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:14:02 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.RegularEnvelope
public import CatLib.CategoryTheory.Homological.Relative.AllowableExact

/-! # The canonical ground-split projective presentation of an algebra

The augmentation from the rank-one free enveloping module splits
by `a ↦ a ⊗ 1`. This requires no flatness assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
open InternalHochschild
variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
local notation "R" => A ⊗[k] Aᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A


abbrev free := ModuleCat.of (R) (R)

/-- Multiplication of the two outside factors. -/
def multiply : free k A ⟶ regular k A :=
  ModuleCat.ofHom (X := free k A) (Y := regular k A)
    (LinearMap.toSpanSingleton (R) (regular k A) (show regular k A from (1 : A)))

theorem multiply_tmul (a b : A) :
    (multiply k A).hom (a ⊗ₜ[k] MulOpposite.op b) = (show regular k A from a*b) := by
  have h := regular_tmul k A a b 1
  rw [one_mul] at h
  exact h

def insert : (U).obj (regular k A) ⟶ (U).obj (free k A) :=
  ModuleCat.ofHom (X := (U).obj (regular k A)) (Y := (U).obj (free k A))
    { toFun := fun x => (show A from x) ⊗ₜ[k] (1 : Aᵐᵒᵖ)
      map_add' := fun x y => TensorProduct.add_tmul (show A from x) (show A from y) _
      map_smul' := by
        intro r x
        have e := (identify k A A (Bimod.regular (a₀))).map_smul r x
        change (show A from r • x) = r • (show A from x) at e
        change (show A from r • x) ⊗ₜ[k] (1 : Aᵐᵒᵖ) =
          algebraMap k (R) r * ((show A from x) ⊗ₜ[k] (1 : Aᵐᵒᵖ))
        rw [e, ← Algebra.smul_def, TensorProduct.smul_tmul'] }

theorem split_multiply : IsSplitEpi ((U).map (multiply k A)) := by
  refine IsSplitEpi.mk' ⟨insert k A, ?_⟩
  ext x
  exact (multiply_tmul k A x 1).trans (mul_one (show A from x))

theorem free_projective : Projective (free k A) :=
  @ModuleCat.projective_of_categoryTheory_projective _ _ _ (inferInstanceAs (Module.Projective (R) (R)))

theorem presentation : AllowableExact (U) (kernel.ι (multiply k A)) (multiply k A) where
  zero := kernel.condition _
  split := split_multiply k A
  exact := by
    let := split_multiply k A
    let : Epi (multiply k A) := (U).epi_of_epi_map inferInstance
    exact { exact := ShortComplex.exact_kernel _ }

end CatLib.Enveloping
