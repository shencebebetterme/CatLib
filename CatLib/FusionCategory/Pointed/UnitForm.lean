/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:36:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.TensorCategory.SimpleFamily

/-! # The quadratic form of a braided finite tensor category

The double braiding of invertible objects is the polarization of their
self-braiding. Linear braided tensor functors preserve these scalars.
This extends Ce Shen's calculations for marked metric quotients.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Finite
variable (k : Type*) [Field k] (C : Type*) [Category* C]
  [FiniteTensorCategory k C] [BraidedCategory C]

/-- Self-braiding on the actual representatives, in intrinsic coordinates. -/
theorem self_fusionForm (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (β_ (rep x) (rep x)).hom = ((fusionForm k C).q x : k) • 𝟙 _ := by
  exact self_spec (hasScalarEnd_unit k (C := C)) x

/-- The polarization is the scalar of the double braiding. -/
theorem polarization_spec (x y : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (β_ (rep x) (rep y)).hom ≫ (β_ (rep y) (rep x)).hom =
      (polarization (fusionForm k C).q x y : k) • 𝟙 _ := by
  let := finiteUnits k C
  let s := hasScalarEnd_unit k (C := C)
  have p : polarization (fusionForm k C).q x y = monodromy s x y := by
    change polarization (self s) x y = _
    rw [polarization, self_mul, mul_div_cancel_left, monodromy_comm]
  rw [p]
  exact monodromy_spec s x y

theorem centralizes_rep_iff (x y : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    Centralizes (rep x) (rep y) ↔ polarization (fusionForm k C).q x y = 1 := by
  let := finiteUnits k C
  change (β_ (rep x) (rep y)).hom ≫ (β_ _ _).hom = 𝟙 _ ↔ _
  rw [polarization_spec k C]
  constructor
  · intro e
    apply Units.ext
    apply (((invertible x).tensor (invertible y)).hasScalarEnd (hasScalarEnd_unit k)).smul_id_injective
    rw [e, Units.val_one, one_smul]
  · intro h
    rw [h, Units.val_one, one_smul]

end Finite

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [BraidedCategory C] [BraidedCategory D]

variable (k C) in
/-- The self-crossing scalar of a tensor-invertible object. -/
abbrev raw (x : (Skeleton C)ˣ) : kˣ :=
  letI := finiteUnits k C
  (fusionForm k C).q x

theorem raw_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (x : (Skeleton C)ˣ) :
    raw k D (Units.map (Skeleton.monoidHom F) x) = raw k C x := by
  let y := Units.map (Skeleton.monoidHom F) x
  let e : F.obj (rep x) ≅ rep y := (fromSkeletonToSkeletonIso _).symm
  have t := (invertible x).map F
  apply Units.ext
  apply ((t.tensor t).hasScalarEnd (hasScalarEnd_unit k)).smul_id_injective
  exact (self_spec_of_iso (hasScalarEnd_unit k (C := D)) e).symm.trans
    (TensorCategory.map_braiding_self_eq_smul F (self_fusionForm k C x))

theorem raw_product (x y : (Skeleton C)ˣ) (h : Centralizes (rep x) (rep y)) :
    raw k C (x * y) = raw k C x * raw k C y := by
  let := finiteUnits k C
  have p := (centralizes_rep_iff k C x y).mp h
  rw [polarization, div_eq_one] at p
  exact p

theorem polarization_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    (x y : (Skeleton C)ˣ) :
    let f := Units.map (Skeleton.monoidHom F)
    polarization (raw k D) (f x) (f y) = polarization (raw k C) x y := by
  dsimp only [polarization]
  rw [← map_mul, raw_map, raw_map, raw_map]

end CatLib.PointedBraiding
