/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:34:17 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm
public import CatLib.FusionCategory.Pointed.Braided.Transport
public import CatLib.FusionCategory.Pointed.InvertibleLabels

/-! # The pre-metric group of the invertible part

The tensor-invertible classes of a fusion category form a finite group.
For a braided fusion category, self-braiding gives its quadratic form.
The construction respects braided functors without any pointedness
assumption. The scalar notation and results about its transport and
products generalize Ce Shen's arguments for marked metric quotients.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

variable (k C) in
theorem raw_bound :
    Finite (Skeleton C)ˣ ∧
      (Nat.card (Skeleton C)ˣ : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  refine ⟨finiteUnits k C, ?_⟩
  rw [← fpDim_invertibles k, ← fpDim_top]
  exact strictMono_fpDim.monotone le_top

variable [BraidedCategory C] [BraidedCategory D]

variable (k C) in
/-- The self-crossing scalar of a tensor-invertible object. -/
abbrev raw (x : (Skeleton C)ˣ) : kˣ :=
  letI := finiteUnits k C
  (fusionForm k C).q x

theorem raw_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (x : (Skeleton C)ˣ) :
    raw k D (Units.map (Skeleton.monoidHom F) x) = raw k C x := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let y := Units.map (Skeleton.monoidHom F) x
  let e : F.obj (rep x) ≅ rep y := (fromSkeletonToSkeletonIso _).symm
  have t := (invertible x).map F
  let := (t.tensor t).simple
  apply Units.ext
  apply smul_left_injective k (id_nonzero (F.obj (rep x) ⊗ F.obj (rep x)))
  exact (self_spec_of_iso (split_of_isAlgClosed D k) e).symm.trans
    (TensorCategory.map_braiding_self_eq_smul F (self_fusionForm k C x))

theorem raw_product (x y : (Skeleton C)ˣ) (h : Centralizes (rep x) (rep y)) :
    raw k C (x * y) = raw k C x * raw k C y := by
  let := finiteUnits k C
  have p := (centralizes_rep_iff k C x y).mp h
  rw [polarization, div_eq_one] at p
  exact p

end CatLib.PointedBraiding
