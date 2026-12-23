/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:46:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneratorIndex
public import CatLib.FusionCategory.CommutingJoin

/-! # Adjoint products of a tensor generator commuting with its dual -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
    {X : C} (normal : Commute (fusionObjectClass k X) (fusionObjectClass k Xᘁ))

include normal in
theorem adjoint_power_class (n : ℕ) :
    fusionObjectClass k (tensorPowerObject X n ⊗ (tensorPowerObject X n)ᘁ) =
      fusionObjectClass k (tensorPowerObject (X ⊗ Xᘁ) n) := by
  rw [fusionObjectClass_power]
  induction n with
  | zero =>
    change fusionObjectClass k (𝟙_ C ⊗ (𝟙_ C)ᘁ) = _
    rw [fusionObjectClass_iso k ((λ_ _) ≪≫ rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit),
      ← fusionObjectClass_iso k (fusionUnitClassRepIso k),fusionObjectClass_rep,
      fusionClassBasis_unit,pow_zero]
  | succ n ih =>
    let Y := tensorPowerObject X n
    change fusionObjectClass k ((X ⊗ Y) ⊗ (X ⊗ Y)ᘁ) = _
    rw [fusionObjectClass_tensor,fusionObjectClass_iso k (rightDualTensorIso X Y),
      fusionObjectClass_tensor,fusionObjectClass_tensor,mul_assoc,← mul_assoc _ _ (fusionObjectClass k Xᘁ),
      ← fusionObjectClass_tensor k Y Yᘁ,ih]
    rw [fusionObjectClass_tensor k X Xᘁ,pow_succ,← mul_assoc,((Commute.refl (fusionObjectClass k X)).mul_right normal).pow_right n |>.eq]
    simp only [mul_assoc]

include normal in
/-- For this generator the single product X ⊗ X* controls the adjoint
subcategory. There is no commutativity assumption on the other classes. -/
theorem IsTensorGenerator.adjoint_mem (h : IsTensorGenerator X)
    {P : ObjectProperty C} (t : IsTensorSubcategory P) (mem : P (X ⊗ Xᘁ))
    (i : SimpleClass C) : P (i.rep ⊗ i.repᘁ) := by
  obtain ⟨n,hn⟩ := (isTensorGenerator_iff_powerGenerates k X).mp h i
  obtain ⟨f,hf⟩ := (tensorPower_coeff_iff k X i n).mp hn
  let := mono_of_nonzero_from_simple hf
  let r := ClosedSimpleClasses.retractOfMono (k := k) f
  let s : Retract (i.repᘁ : C) ((tensorPowerObject X n)ᘁ : C) :=
    ⟨r.rᘁ,r.iᘁ,by rw [← comp_rightAdjointMate,r.retract,rightAdjointMate_id]⟩
  let : Mono (r.i ⊗ₘ s.i) := mono_of_mono_fac (show (r.i ⊗ₘ s.i) ≫ (r.r ⊗ₘ s.r) = 𝟙 _ by
    rw [tensorHom_comp_tensorHom,r.retract,s.retract,id_tensorHom_id])
  apply t.of_mono (r.i ⊗ₘ s.i)
  have power (m : ℕ) : P (tensorPowerObject (X ⊗ Xᘁ) m) := by
    induction m with
    | zero => exact t.unit
    | succ _ ih => exact t.tensor mem ih
  apply (t.iff_support k _).mpr
  intro j hj
  apply (t.iff_support k _).mp (power n) j
  have eq := congrArg (fun z => (fusionClassBasis (C := C) k).repr z j)
    (adjoint_power_class k normal n)
  have coord (Z : C) : (fusionClassBasis k).repr (fusionObjectClass k Z) j =
      (Module.finrank k (j.rep ⟶ Z) : ℤ) := fusionObjectClass_coord k Z j
  simp only [coord,Int.natCast_inj] at eq
  apply (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
  rw [← eq]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr hj

end CatLib
