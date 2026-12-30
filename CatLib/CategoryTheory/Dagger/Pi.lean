/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:30:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Pi
public import CatLib.CategoryTheory.Dagger.Norm
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Products of dagger and C*-categories

Adjoints are pointwise. For a finite product the maximum of the norms
is a complete C*-norm, including for the empty product. Neither
finite-dimensionality nor a common bound on object dimensions is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe v
variable {I : Type*} {M : I → Type*} [∀ i, Category.{v} (M i)]

/-- Coordinatewise adjoints, for an arbitrary product. -/
instance DaggerCategory.pi [∀ i, DaggerCategory (M i)] : DaggerCategory (∀ i, M i) where
  dagger f i := dagger (f i)
  dagger_id X := funext fun i => DaggerCategory.dagger_id (X i)
  dagger_comp f g := funext fun i => DaggerCategory.dagger_comp (f i) (g i)
  dagger_dagger f := funext fun i => DaggerCategory.dagger_dagger (f i)

theorem Unitary.preservesDagger_eval [∀ i, DaggerCategory (M i)] (i : I) :
    Unitary.PreservesDagger (CategoryTheory.Pi.eval M i) := fun _ => rfl

namespace CStarCategory
variable [∀ i, Preadditive (M i)] [∀ i, Linear ℂ (M i)] [∀ i, CStarCategory (M i)]
    [Finite I]

/-- The C*-norm on the product is the supremum norm. -/
@[instance_reducible] def pi : CStarCategory (∀ i, M i) := by
  let := Fintype.ofFinite I
  let (i : I) (X Y : M i) := homNormedAddCommGroup X Y
  let (i : I) (X Y : M i) := homNormedSpace X Y
  let (i : I) (X Y : M i) := complete X Y
  let n (X Y : ∀ i, M i) : Norm (X ⟶ Y) := inferInstanceAs (Norm (∀ i, X i ⟶ Y i))
  let core (X Y : ∀ i, M i) : letI := n X Y; NormedSpace.Core ℂ (X ⟶ Y) :=
    { norm_nonneg f := _root_.norm_nonneg (show ∀ i, X i ⟶ Y i from f)
      norm_smul r f := _root_.norm_smul r (show ∀ i, X i ⟶ Y i from f)
      norm_triangle f g := norm_add_le (show ∀ i, X i ⟶ Y i from f) g
      norm_eq_zero_iff f := norm_eq_zero (a := (show ∀ i, X i ⟶ Y i from f)) }
  exact {
    toDaggerCategory := DaggerCategory.pi
    dagger_add f g := funext fun i => dagger_add (f i) (g i)
    dagger_smul z f := funext fun i => dagger_smul z (f i)
    homNorm := n
    normCore := core
    complete X Y := by
      let := n X Y
      let := NormedAddCommGroup.ofCore (core X Y)
      let e : (X ⟶ Y) ≃ₗ[ℂ] (∀ i, X i ⟶ Y i) :=
        { toFun := fun f i => f i
          invFun := fun f i => f i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let i : (X ⟶ Y) ≃ₗᵢ[ℂ] (∀ i, X i ⟶ Y i) := ⟨e, fun _ => rfl⟩
      exact i.toIsometryEquiv.completeSpace
    norm_comp_le {X Y Z} f g := by
      change ‖(fun i => f i ≫ g i)‖ ≤ ‖(fun i => f i)‖ * ‖(fun i => g i)‖
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))).2
        fun i => (norm_comp_le (f i) (g i)).trans ?_
      exact mul_le_mul (norm_le_pi_norm (fun i => f i) i) (norm_le_pi_norm (fun i => g i) i)
        (norm_nonneg _) (_root_.norm_nonneg _)
    norm_comp_dagger {X Y} f := by
      let g := fun i => f i ≫ dagger (f i)
      change ‖g‖ = ‖(fun i => f i)‖ ^ 2
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun i => ?_
        exact (norm_comp_dagger (f i)).le.trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun i => f i) i) 2)
      · have le : ‖(fun i => f i)‖ ≤ √‖g‖ := by
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
          exact Real.le_sqrt_of_sq_le ((norm_comp_dagger (f i)).symm.le.trans (norm_le_pi_norm g i))
        exact (pow_le_pow_left₀ (_root_.norm_nonneg _) le 2).trans_eq
          (Real.sq_sqrt (_root_.norm_nonneg _))
    comp_dagger_positive f :=
      ⟨fun i => (comp_dagger_positive (f i)).choose,
        funext fun i => (comp_dagger_positive (f i)).choose_spec⟩ }

attribute [local instance] pi

/-- Bounds on a product morphism can be checked coordinatewise. -/
theorem pi_norm_le_iff {X Y : ∀ i, M i} (f : X ⟶ Y) {r : ℝ} (hr : 0 ≤ r) :
    norm f ≤ r ↔ ∀ i, norm (f i) ≤ r := by
  let := Fintype.ofFinite I
  let (i : I) (x y : M i) := homNormedAddCommGroup x y
  exact pi_norm_le_iff_of_nonneg (x := fun i => f i) hr

theorem norm_eval_le {X Y : ∀ i, M i} (f : X ⟶ Y) (i : I) :
    norm (f i) ≤ norm f :=
  (pi_norm_le_iff f (norm_nonneg f)).mp le_rfl i

end CStarCategory

variable [∀ i, DaggerCategory (M i)]

theorem isUnitaryIso_pi_iff {X Y : ∀ i, M i} (e : X ≅ Y) :
    IsUnitaryIso e ↔ ∀ i, IsUnitaryIso ((CategoryTheory.Pi.eval M i).mapIso e) :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem Unitary.PreservesDagger.pi {N : I → Type*} [∀ i, Category (N i)]
    [∀ i, DaggerCategory (N i)] {F : ∀ i, M i ⥤ N i} (h : ∀ i, Unitary.PreservesDagger (F i)) :
    Unitary.PreservesDagger (Functor.pi F) :=
  fun f => funext fun i => h i (f i)

end CatLib
