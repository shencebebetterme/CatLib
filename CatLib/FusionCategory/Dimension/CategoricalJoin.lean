/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:33:45 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalCentralizer
public import CatLib.FusionCategory.Dimension.CentralizerFormula

/-! # The categorical dimension of a join of fusion subcategories

The positive section of the Drinfeld center preserves intersections, joins, and
the squared norms of simple objects. Hence the dimension formula in a
nondegenerate braided category applies also to degenerate braided categories.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)
local notation "P" => Center.ofBraided C

/-- The standard positive lift of the underlying object recovers an object of a positive image. -/
def positiveLiftIso (S : ClosedSimpleClasses k C) (Z : Center C) (h : (positiveImage S).property Z) :
    (P).obj Z.1 ≅ Z :=
  Center.isoMk (X := (P).obj Z.1) (Y := Z) ⟨𝟙 _, fun U => by
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact ((positiveImage_property S Z).mp h).1 U⟩

theorem positiveImage_inf (A B : ClosedSimpleClasses k C) :
    positiveImage (A ⊓ B) = positiveImage A ⊓ positiveImage B := by
  apply SetLike.ext
  intro j
  change (positiveImage (A ⊓ B)).mem j ↔ (positiveImage A).mem j ∧ (positiveImage B).mem j
  simp only [← ClosedSimpleClasses.simple_rep, positiveImage_property, ClosedSimpleClasses.property_inf]
  constructor
  · rintro ⟨h, a, b⟩
    exact ⟨⟨h,a⟩,h,b⟩
  · rintro ⟨⟨h,a⟩,_,b⟩
    exact ⟨h,a,b⟩

theorem positiveImage_mono {A B : ClosedSimpleClasses k C} (le : A ≤ B) : positiveImage A ≤ positiveImage B := by
  apply (ClosedSimpleClasses.property_le_iff _ _).mp
  intro Z h
  exact (positiveImage_property B Z).mpr (((positiveImage_property A Z).mp h).imp_right
    ((ClosedSimpleClasses.property_le_iff A B).mpr le _))

variable [Fintype (SimpleClass (Center C))]

/-- Tensor generation commutes with the positive embedding into the center. -/
theorem positiveImage_sup (A B : ClosedSimpleClasses k C) :
    positiveImage (A ⊔ B) = positiveImage A ⊔ positiveImage B := by
  have le : positiveImage A ⊔ positiveImage B ≤ positiveImage (A ⊔ B) :=
    sup_le (positiveImage_mono le_sup_left) (positiveImage_mono le_sup_right)
  apply le_antisymm _ le
  by_contra h
  have lt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_not_ge le h)
  have prod := (positiveImage A).fpDim_mul_eq_sup_mul_inf (positiveImage B)
  rw [← positiveImage_inf, fpDim_positiveImage, fpDim_positiveImage, fpDim_positiveImage,
    A.fpDim_mul_eq_sup_mul_inf B] at prod
  rw [fpDim_positiveImage] at lt
  exact lt.ne' (mul_right_cancel₀ (A ⊓ B).fpDim_pos.ne' prod)

private instance : (P).Additive where
  map_add := by intros; apply Center.ext; rfl
private instance : (P).Linear k where
  map_smul := by intros; apply Center.ext; rfl

/-- Positive lifts preserve the sum of the squared norms of the supported simple objects. -/
theorem categoricalDim_positiveImage (S : ClosedSimpleClasses k C) :
    (positiveImage S).categoricalDim = S.categoricalDim := by
  let T := positiveImage S
  let F := Center.ofBraided C
  let ff := centerOfBraidedFullyFaithful (C := C)
  let := ff.full
  let := ff.faithful
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨_,_⟩ := exact_of_all_projective F
  let (X : C) [Simple X] : Simple (F.obj X) := by
    let : Simple ((Center.forget C).obj (F.obj X)) := inferInstanceAs (Simple X)
    exact (Center.forget C).simple_of_simple_obj _
  let lift (i : S.Label) : T.Label := ⟨SimpleClass.of (F.obj i.val.rep), (T.simple_rep _).mp
    (T.property.prop_of_iso (SimpleClass.repOfIso _).symm ((positiveImage_property S _).mpr
      ⟨fun _ => rfl, (S.simple_rep _).mpr i.property⟩))⟩
  have bij : Function.Bijective lift := by
    constructor
    · intro i j eq
      obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (congrArg Subtype.val eq :
        SimpleClass.of (F.obj i.val.rep) = SimpleClass.of (F.obj j.val.rep))
      exact Subtype.ext (by simpa using SimpleClass.of_eq_iff.mpr ⟨ff.preimageIso e⟩)
    · intro j
      have hj := (T.simple_rep _).mpr j.property
      let Z := j.val.rep
      let e := positiveLiftIso S Z hj
      let : Simple (F.obj Z.1) := Simple.of_iso e
      let : Simple Z.1 := F.simple_of_simple_obj _
      let i : S.Label := ⟨SimpleClass.of Z.1, (S.simple_rep _).mp
        (S.property.prop_of_iso (SimpleClass.repOfIso _).symm ((positiveImage_property S _).mp hj).2)⟩
      refine ⟨i, Subtype.ext ?_⟩
      exact (SimpleClass.of_eq_iff.mpr ⟨F.mapIso (SimpleClass.repOfIso Z.1) ≪≫ e⟩).trans j.val.of_rep
  let t := simpleDoubleDualIso (C := C) k
  let s := simpleDoubleDualIso (C := Center C) k
  obtain ⟨ψ, -⟩ := exists_natIso_extending_simples k (F := doubleDual (Center C)) s
  rw [S.categoricalDim_eq_sum t, T.categoricalDim_eq_sum s]
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective lift bij)
  intro i
  let e : (lift i).val.rep ≅ F.obj i.val.rep := SimpleClass.repOfIso _
  refine (squaredNormOfIso_map k F (t i.val) (ψ.app (F.obj i.val.rep))).symm.trans ?_
  symm
  with_unfolding_all apply squaredNormOfIso_congr k e

end CatLib.FusionCenter

namespace CatLib.ClosedSimpleClasses
open FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)

/-- EGNO 8.21.3. The categorical dimensions satisfy the product formula for any braiding. -/
theorem categoricalDim_mul_eq_sup_mul_inf (A B : ClosedSimpleClasses k C) :
    A.categoricalDim * B.categoricalDim = (A ⊔ B).categoricalDim * (A ⊓ B).categoricalDim := by
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  simpa only [← positiveImage_sup, ← positiveImage_inf, categoricalDim_positiveImage] using
    (positiveImage A).categoricalDim_mul_eq_sup_mul_inf_of_nondegenerate
      (positiveImage B) (isMugerNondegenerate_center k)

end CatLib.ClosedSimpleClasses
