/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:14:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.FusionCategory.SuperWitt.Basic
public import CatLib.FusionCategory.SuperWitt.OddLineLabels
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.GroupTheory.PreMetricComplement

/-! # Even objects in a pointed category containing a transparent fermion

The self-braiding of a transparent odd line detects a non-square in the
group of invertible simple classes. A sign character separating it from
the unit defines the even fusion subcategory in EGNO 9.15.4(ii).
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] (B : SuperCenter k C) (pt : IsPointedTensorCategory (C := C))
local notation "U" => B.F.obj (SVec.oddLine k)
local notation "G" => (Skeleton C)ˣ
local notation "T" => Multiplicative (ZMod 2)


/-- The class of the image of the purely odd line. -/
def oddClass : G := ((isTensorInvertible_iff_isUnit U).mp ((SVec.oddLine_invertible k).map B.F)).unit

theorem oddClass_spec : toSkeleton U = B.oddClass.val := rfl

include pt in
/-- A character of the actual group of invertible isomorphism classes
which is nontrivial on the specified odd line. -/
theorem exists_sign : ∃ χ : G →* T, χ B.oddClass = Multiplicative.ofAdd 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := PointedFusionCategory.ofExisting k C pt
  let := PointedBraiding.finiteUnits k C
  let Q := PointedBraiding.fusionForm k C
  let s := hasScalarEnd_unit k (C := C)
  let u := B.oddClass
  let e : U ≅ rep u := (toSkeleton_eq_toSkeleton_iff.mp (B.oddClass_spec.trans (toSkeleton_fromSkeleton_obj _).symm)).some
  have non : Q.q u ≠ 1 := by
    intro one
    have id := self_spec_of_iso s e
    change self s u = 1 at one
    rw [one,Units.val_one,one_smul] at id
    have neg : (β_ U U).hom = -𝟙 _ := by
      apply (cancel_mono (Functor.LaxMonoidal.μ B.F _ _)).mp
      rw [←Functor.LaxBraided.braided,SVec.oddLine_crossing,B.F.map_neg,B.F.map_id,Preadditive.comp_neg,
        Preadditive.neg_comp,Category.comp_id,Category.id_comp]
    let inv := (SVec.oddLine_invertible k).map B.F
    let : Simple (U ⊗ U) := (inv.tensor inv).simple
    have contrary : (-1 : k) = 1 := smul_left_injective k (id_nonzero (U ⊗ U))
      (by simpa using neg.symm.trans id)
    norm_num at contrary
  have rad (v : G) : polarization Q.q u v = 1 := by
    change polarization (self s) u v = 1
    rw [polarization,self_mul,mul_div_cancel_left,monodromy_comm s v u]
    have tr := (B.transparent U).mp (B.F.obj_mem_essImage _) (rep v)
    have tv : Centralizes (rep u) (rep v) := (tr.symm.of_mono_right e.inv).symm
    have mon := monodromy_spec s u v
    change (doubleBraiding (rep u) (rep v)).hom = _ at mon
    rw [tv] at mon
    let : Simple (rep u ⊗ rep v) := ((invertible u).tensor (invertible v)).simple
    exact Units.ext (smul_left_injective k (id_nonzero _) (by simpa using mon.symm))
  exact Q.exists_sign_character u non rad

/-- The even simple classes for a character of the invertible group. -/
def evenClasses (χ : G →* T) : ClosedSimpleClasses k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact ClosedSimpleClasses.ofTensorClosed k (fun i => χ (simpleClassEquivTensorUnits pt i) = 1) (by
    have hu : simpleClassEquivTensorUnits pt (fusionUnitClass k) = 1 := by
      apply Units.ext
      exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso k⟩)
    rw [hu,map_one]) (by
      intro i j l hi hj occ
      obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero occ)
      let : Simple (i.rep ⊗ j.rep) := ((pt i.rep inferInstance).tensor (pt j.rep inferInstance)).simple
      let := isIso_of_hom_simple hf
      have pair : simpleClassEquivTensorUnits pt l = simpleClassEquivTensorUnits pt i * simpleClassEquivTensorUnits pt j := by
        apply Units.ext
        simp only [Units.val_mul,simpleClassEquivTensorUnits_val,← Skeleton.toSkeleton_tensorObj]
        exact toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso f⟩
      rw [pair,map_mul,hi,hj,one_mul])

end CatLib.SuperCenter
