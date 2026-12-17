/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:16:15 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PointedParity
public import CatLib.FusionCategory.MugerIntersection

/-! # The centralizer of the even subcategory in a pointed category -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (B : SuperCenter k C) (pt : IsPointedTensorCategory (C := C))
local notation "G" => (Skeleton C)ˣ
local notation "T" => Multiplicative (ZMod 2)
local notation "U" => B.F.obj (SVec.oddLine k)




omit [Fintype (SimpleClass C)] in
/-- In a pointed category every odd simple is obtained by tensoring
an even simple with the transparent odd line. Hence centralizing
all even objects is equivalent to transparency. -/
theorem even_centralizer_test (χ : (Skeleton C)ˣ →* Multiplicative (ZMod 2))
    (odd : χ B.oddClass = Multiplicative.ofAdd 1) (W : C) :
    B.F.essImage W ↔ ∀ V : (evenClasses (k := k) pt χ).Category, Centralizes V.obj W := by
  classical
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let f := simpleClassEquivTensorUnits pt
  let u := B.oddClass
  rw [B.transparent]
  refine ⟨fun h V => (h _).symm, fun h => ?_⟩
  suffices all : braidedCentralizer (⊤ : ObjectProperty C) W from fun Y => all Y trivial
  apply (transparent_iff_simple k W).mpr
  intro j
  have test : ∀ t : T, t = 1 ∨ t = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  rcases test (χ (f j)) with even | eq
  · exact (h ⟨j.rep,((evenClasses (k := k) pt χ).simple_rep j).mpr even⟩).symm
  · let g := u⁻¹ * f j
    let l := f.symm g
    have val : f l = g := f.apply_symm_apply g
    have even : (evenClasses (k := k) pt χ).mem l := by
      change χ (f l) = 1
      rw [val,show g = u⁻¹ * f j from rfl,map_mul,map_inv,eq,←odd,inv_mul_cancel]
    have pair : Nonempty (j.rep ≅ U ⊗ l.rep) := by
      apply toSkeleton_eq_toSkeleton_iff.mp
      rw [Skeleton.toSkeleton_tensorObj]
      change (f j).val = u.val * (f l).val
      rw [←Units.val_mul,val,show u * g = f j by simp [g]]
    have t := (B.transparent U).mp (B.F.obj_mem_essImage _) W
    exact (t.tensor_left (h ⟨l.rep,((evenClasses (k := k) pt χ).simple_rep l).mpr even⟩)).symm.of_mono_right pair.some.hom

omit [CharZero k] in
include pt in
/-- Pointedness passes to every full fusion subcategory. -/
theorem pointed_subcategory (D : ClosedSimpleClasses k C) :
    IsPointedTensorCategory (C := D.Category) := by
  let := SimpleClass.fintype k D.Category
  intro X hX
  let a := SimpleClass.of X
  let i := D.simpleEquiv a
  have dim : fusionFPDim k a.rep = 1 := by
    rw [D.fpDim_obj,←fusionFPDim_iso k (D.underlyingRepIso a)]
    exact fusionFPDim_rep_of_invertible k i.val (pt _ inferInstance)
  have isInv : IsTensorInvertible a.rep := tensorInvertible_of_fusionFPDim_sq k a (by rw [dim,one_pow])
  obtain ⟨Y,⟨l⟩,⟨r⟩⟩ := isInv
  let e := (SimpleClass.repOfIso X).symm
  exact ⟨Y,⟨whiskerRightIso e Y ≪≫ l⟩,⟨whiskerLeftIso Y e ≪≫ r⟩⟩

end CatLib.SuperCenter
