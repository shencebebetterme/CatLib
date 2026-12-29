/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:58:33 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Gram

/-! # Lifting the pointed part of an arbitrary A₄ realization to its center -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
open FusionCenter.Restriction
namespace Gram

abbrev entry (e : Fin 4 ≃ SimpleClass C) (b : L) (i : Fin 4) := coeff b (e i)

def matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![4,2,1,1; 2,10,2,2; 1,2,4,1; 1,2,1,4]

include h

theorem unit : e 0 = fusionUnitClass ℂ := (RankFour.Model.repA4.table_laws.simple_labels ℂ e h).1

theorem unit_row (i : Fin 4) :
    entry e (fusionUnitClass ℂ) i = if i = 0 then 1 else 0 := by
  let f : (fusionUnitClass (C := Center C) ℂ).rep.1 ≅ (e 0).rep :=
    (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm ≪≫ eqToIso (congrArg SimpleClass.rep (unit h).symm)
  unfold entry coeff
  rw [(Linear.homCongr ℂ (Iso.refl _) f).finrank_eq,simpleClass_hom_finrank]
  simp

variable [Fintype (SimpleClass C)]

theorem mass (b : L) : fusionFPDim ℂ b.rep =
    ((entry e b 0 + 3 * entry e b 1 + entry e b 2 + entry e b 3 : ℕ) : ℝ) := by
  rw [← fpDim_center_underlying, fusionFPDim_sum_simples, ← e.sum_comp]
  norm_num [Fin.sum_univ_four,entry,coeff,fpDim h,dimensions,mul_comm]

theorem divides (b : L) (v : entry e b 0 ≠ 0) :
    entry e b 0 + 3 * entry e b 1 + entry e b 2 + entry e b 3 ∣ 12 := by
  have d : fusionGlobalFPDim (C := C) ℂ = ((12 : ℕ) : ℝ) := by rw [total h]; norm_num
  unfold entry at v
  rw [unit h] at v
  obtain ⟨n,eq,dvd⟩ := vacuum_fpDim_dvd d b v
  rw [mass h] at eq
  exact (Nat.cast_injective (R := ℝ) eq).symm ▸ dvd

variable [Fintype (SimpleClass (Center C))]

theorem gram (i j : Fin 4) : ∑ b, entry e b i * entry e b j = matrix i j := by
  refine (induction_gram_numbered e i j).trans ?_
  rw [h]
  exact (show ∀ i j, ∑ l, ∑ k, T i l k * T l j k = matrix i j by decide +kernel) i j

/-- There is one central simple containing all three invertible labels. -/
theorem common_row :
    ∃ a, entry e a 0 = 1 ∧ entry e a 2 = 1 ∧ entry e a 3 = 1 := by
  exact overlap (gram h 0 0) (gram h 0 1) (gram h 0 2) (gram h 0 3) (divides h)
    (fusionUnitClass ℂ) (unit_row h 0) (unit_row h 1) (unit_row h 2) (unit_row h 3)

theorem row_unique {a b : L} (v : entry e a 0 = 1) (g : entry e a 2 = 1)
    (w : entry e b 0 ≠ 0) (k : entry e b 2 ≠ 0) : b = a :=
  of_not_not fun ne => (Nat.mul_ne_zero w k) (off_intersection (gram h 0 2) v g ne)

/-- A lift of one generator suffices. Its square covers the other nontrivial line. -/
theorem central_generator : ∃ b : L, IsTensorInvertible b.rep ∧
    Nonempty (b.rep.1 ≅ (e 2).rep) := by
  obtain ⟨a,v,g,j⟩ := common_row h
  obtain ⟨b,vb,xb,gb,jb⟩ := pure (gram h 2 2) (gram h 2 1)
    (gram h 0 2) (gram h 2 3) v g j
  have inv : IsTensorInvertible b.rep := tensorInvertible_of_fusionFPDim_sq ℂ b
    (by rw [mass h,vb,xb,gb,jb]; norm_num)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple b.rep.1 := (inv.map (Center.forget C)).simple
  have pos : 0 < Module.finrank ℂ ((e 2).rep ⟶ b.rep.1) := Nat.zero_lt_one.trans_eq gb.symm
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple hf
  exact ⟨b,inv,⟨(asIso f).symm⟩⟩

end Gram
end CatLib.RankFour.RepA4
