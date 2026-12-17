/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:57:33 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalJoin
public import CatLib.FusionCategory.Dimension.CategoricalUnit

/-! # The center dimension formula for an arbitrary braided fusion category

Inside the Drinfeld center the two lifts of the category have opposite crossings.
They centralize one another and both have the original categorical dimension.
Applying (8.81) there proves (9.8) without sphericalizing the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)
local notation "T" => (⊤ : ClosedSimpleClasses k C)
local notation "N" => negativeClasses k C

/-- The centralizer of the full positive section is the full negative section. -/
theorem centralizer_positiveImage_top : (positiveImage (T)).centralizer = N := by
  apply SetLike.ext
  intro j
  change (positiveImage (T)).centralizer.mem j ↔ (N).mem j
  rw [← simple_rep, ← simple_rep, ClosedSimpleClasses.centralizer, centralizerClasses_property, negativeClasses_property]
  constructor
  · intro h U
    exact (centralizes_positive_iff _ U).mp (h _ ((positiveImage_property (T) _).mpr
      ⟨fun _ => rfl, fun _ _ => True.intro⟩))
  · intro h Z hz
    exact ((centralizes_positive_iff _ Z.1).mpr (h Z.1)).of_mono_right (positiveLiftIso (T) Z hz).inv

variable [Fintype (SimpleClass (Center C))]
/-- Reversing the ambient braiding turns the negative lift into the positive lift.
The underlying tensor structure and its squared norms are unchanged. -/
theorem categoricalDim_negativeClasses : (N).categoricalDim = (T).categoricalDim := by
  let A := N
  have hA (Z : Center C) := negativeClasses_property (k := k) Z
  let : BraidedCategory C := reverseBraiding C
  let : BraidedFusionCategory k C := BraidedFusionCategory.ofExisting k C
  have eq : A = positiveImage (T) := by
    apply SetLike.ext
    intro j
    change A.mem j ↔ (positiveImage (T)).mem j
    rw [← simple_rep, ← simple_rep, positiveImage_property]
    exact (hA j.rep).trans (and_iff_left (show (T).property j.rep.1 from fun _ _ => True.intro)).symm
  exact (congrArg categoricalDim eq).trans (categoricalDim_positiveImage (T))

set_option maxHeartbeats 800000 in
/-- Equation (9.8) for braided C, independent of all choices of comparisons with double duals. -/
theorem braided_center_dimension_square
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ b : SimpleClass (Center C), b.rep ≅ (doubleDual (Center C)).obj b.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let A := positiveImage (T)
  have id := A.categoricalDim_mul_centralizer
  rw [(isMugerNondegenerate_iff_centralizer_top (C := Center C) k).mp (isMugerNondegenerate_center k),
    inf_eq_right.mpr (trivial_le A), categoricalDim_trivial (C := Center C) (k := k), mul_one,
    categoricalDim_top t] at id
  change (positiveImage (T)).categoricalDim * (positiveImage (T)).centralizer.categoricalDim = _ at id
  rw [centralizer_positiveImage_top, categoricalDim_negativeClasses, categoricalDim_positiveImage,
    categoricalDim_top s, ← pow_two] at id
  exact id.symm

end CatLib.FusionCenter
