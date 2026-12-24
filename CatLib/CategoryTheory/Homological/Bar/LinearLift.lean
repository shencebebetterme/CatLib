/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:18:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.GradedLift

/-! # Bilinearity of the cochain product of an additive linear comonad
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
local notation "R" => augmented (Comonad.ε G)
local notation "∂" => d (Comonad.ε G)
variable {X Y Z : C} (m n : ℕ)

variable (k : Type*) [CommRing k] [Linear k C]

/-- The adjunction comonad of a linear right adjoint is linear over
the same ring. Abelianity of the categories is unnecessary. -/
theorem comonadLinear {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U) [U.Linear k] :
    (U ⋙ L).Linear k := by
  have : L.Linear k := by
    apply (CategoryTheory.Functor.linear_iff k L).mpr
    intro X r
    apply (a.homEquiv X (L.obj X)).injective
    rw [← Category.comp_id (L.map _), a.homEquiv_naturality_left]
    simp [Adjunction.homEquiv_apply, Linear.smul_comp, Linear.comp_smul]
  infer_instance

variable [G.toFunctor.Linear k]

theorem powerLinear (H : C ⥤ C) [H.Linear k] (i : ℕ) : (power H i).Linear k := by
  induction i with
  | zero => exact (inferInstance : (𝟭 C).Linear k)
  | succ i ih =>
    rw [power_succ]
    infer_instance

theorem extendAt_smul (r : k) (g : T (m+1) X ⟶ Y) :
    extendAt G n m (r • g) = r • extendAt G n m g := by
  induction m generalizing X with
  | zero =>
    let := powerLinear k G.toFunctor n
    rw [extendAt_zero, extendAt_zero, coextend, coextend,
      CategoryTheory.Functor.map_smul, Linear.comp_smul, CategoryTheory.Functor.map_smul]
  | succ m ih => exact ih (X := G.obj X) g

variable [G.toFunctor.Additive]

/-- The graded lift as a linear map. -/
def liftLinear (X Y : C) :
    (T (m+1) X ⟶ Y) →ₗ[k] (T (m+n+1) X ⟶ T (n+1) Y) where
  toFun g := liftMap G m g n
  map_add' g g' := by
    have e : extendAt G n m (g + g') = extendAt G n m g + extendAt G n m g' := by
      rw [← sub_eq_iff_eq_add, ← extendAt_sub, add_sub_cancel_right]
    rw [liftMap_eq, liftMap_eq, liftMap_eq, e, Preadditive.comp_add, smul_add]
  map_smul' r g := by
    rw [liftMap_eq, liftMap_eq, extendAt_smul, Linear.comp_smul, smul_comm]
    rfl

def cochainProduct (X Y Z : C) :
    (T (m+1) X ⟶ Y) →ₗ[k] (T (n+1) Y ⟶ Z) →ₗ[k] (T (m+n+1) X ⟶ Z) :=
  (Linear.comp _ _ Z).comp (liftLinear G m n k X Y)

end CatLib.Bar
