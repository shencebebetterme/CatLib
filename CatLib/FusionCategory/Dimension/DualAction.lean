/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:25:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.TensorCategory.Module.DualLinear

/-! # Dimension and equivariant endofunctors

An additive module endofunctor preserves the positive dimension line of an
indecomposable finite semisimple module category. Thus `d(Fm) = c(F) d(m)`
on all objects, including when `F` is the zero functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsModuleFPDimension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C M : Type*} [Category* C] [FusionCategory k C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M] {d : M → ℝ}

/-- A dimension on a finite semisimple category is constant on isomorphism classes. -/
theorem iso (hd : IsModuleFPDimension (C := C) k d) {m n : M} (e : m ≅ n)
    (ss : IsFiniteSemisimple n) : d m = d n := by
  obtain ⟨_, _, ⟨a⟩⟩ := ss.exists_rep_decomposition
  exact (hd.sum (e ≪≫ a)).trans (hd.sum a).symm

/-- The dimensions of the simple summands give `0 ≤ d(m)` for every `m`. -/
theorem nonneg (hd : IsModuleFPDimension (C := C) k d) {m : M} (ss : IsFiniteSemisimple m) :
    0 ≤ d m := by
  obtain ⟨_, v, ⟨a⟩⟩ := ss.exists_rep_decomposition
  rw [hd.sum a]
  exact Finset.sum_nonneg fun i _ => (hd.simple_pos (v i)).le

/-- Every additive module endofunctor acts by a nonnegative scalar on an
indecomposable dimension line. Adding the identity gives a strictly positive
weight to which proportionality applies even when `F(m) = 0`. -/
theorem endofunctor_scale [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (hd : IsModuleFPDimension (C := C) k d) (F : M ⥤ M) [F.Additive] [F.LeftLinear C]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m, d (F.obj m) = c * d m := by
  have h : IsModuleFPDimension (C := C) k (fun m => d (F.obj m) + d m) := {
    simple_pos i := add_pos_of_nonneg_of_pos (hd.nonneg (ss _)) (hd.simple_pos i)
    sum e := by
      rw [hd.sum (F.mapIso e ≪≫ F.mapBiproduct _), hd.sum e, Finset.sum_add_distrib]
      rfl
    action X m := by
      rw [hd.iso (Functor.LeftLinear.μₗIso F X m).symm (ss _), hd.action, hd.action, mul_add] }
  obtain ⟨a, _, ha⟩ := hd.proportional h irr ss
  have eq (m : M) : d (F.obj m) = (a - 1) * d m := by linarith [ha m]
  refine ⟨a - 1, ?_, eq⟩
  let i := Classical.choice (inferInstance : Nonempty (SimpleClass M))
  exact nonneg_of_mul_nonneg_left ((eq i.rep) ▸ hd.nonneg (ss (F.obj i.rep))) (hd.simple_pos i)

end CatLib.IsModuleFPDimension
