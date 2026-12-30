/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:58:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Join
public import Mathlib.Order.ModularLattice

/-! # Transposition of intervals of braided fusion subcategories

Joining with a fixed fusion subcategory gives the diamond isomorphism
of intervals. It preserves all ratios of Frobenius–Perron dimensions.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

theorem isModularLattice_of_braided : IsModularLattice (Sub) where
  sup_inf_le_assoc_of_le {S} T {H} h := by
    rw [inf_comm,inf_sup_of_le S T H h,inf_comm H T]

attribute [local instance] isModularLattice_of_braided

/-- The canonical interval isomorphism by joining with `T`. The inverse
intersects with `S`. -/
def intervalOrder (S T : Sub) : Set.Icc (S ⊓ T) S ≃o Set.Icc T (S ⊔ T) :=
  infIccOrderIsoIccSup S T

@[simp] theorem intervalOrder_val (S T : Sub) (U : Set.Icc (S ⊓ T) S) :
    (intervalOrder S T U).val = U.val ⊔ T := rfl

@[simp] theorem intervalOrder_symm_val (S T : Sub) (U : Set.Icc T (S ⊔ T)) :
    ((intervalOrder S T).symm U).val = S ⊓ U.val := rfl

/-- Restriction followed by adjoining the fixed subcategory. -/
theorem intervalOrder_extend {S T U : Sub} (a : T ≤ U) (b : U ≤ S ⊔ T) :
    S ⊓ U ⊔ T = U :=
  congrArg Subtype.val ((intervalOrder S T).apply_symm_apply ⟨U,a,b⟩)

/-- Adjoining the fixed subcategory followed by restriction. -/
theorem intervalOrder_restrict {S T U : Sub} (a : S ⊓ T ≤ U) (b : U ≤ S) :
    S ⊓ (U ⊔ T) = U :=
  congrArg Subtype.val ((intervalOrder S T).symm_apply_apply ⟨U,a,b⟩)

/-- Restricting generators through a diamond. The distinguished generator
`U` carries the bottom endpoint, even for an empty finite family. -/
theorem intervalOrder_restrict_generators {S T U : Sub} (a : S ⊓ T ≤ U) (b : U ≤ S)
    {F : Finset (Sub)} (h : ∀ V ∈ F, T ≤ V ∧ V ≤ S ⊔ T) :
    S ⊓ (U ⊔ T ⊔ F.sup id) = U ⊔ F.sup (fun V => S ⊓ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using intervalOrder_restrict a b
  | @insert V F _ ih =>
    have v := h V (Finset.mem_insert_self V F)
    specialize ih (fun W w => h W (Finset.mem_insert_of_mem w))
    rw [Finset.sup_insert,Finset.sup_insert,id_eq]
    have left : U ⊔ T ⊔ (V ⊔ F.sup id) = S ⊓ V ⊔ (U ⊔ T ⊔ F.sup id) := by
      calc
        _ = U ⊔ (S ⊓ V ⊔ T) ⊔ F.sup id := by
          rw [intervalOrder_extend v.1 v.2,← sup_assoc (U ⊔ T) V,sup_assoc U T V,
            sup_eq_right.mpr v.1]
        _ = _ := by ac_rfl
    rw [left,inf_sup_of_le _ _ S inf_le_left,ih,sup_left_comm]

theorem intervalOrder_scale (S T : Sub) (U : Set.Icc (S ⊓ T) S) :
    (intervalOrder S T U).val.fpDim * (S ⊓ T).fpDim = U.val.fpDim * T.fpDim := by
  have e : U.val ⊓ T = S ⊓ T :=
    le_antisymm (inf_le_inf_right _ U.property.2) (le_inf U.property.1 inf_le_right)
  rw [fpDim_mul_eq_sup_mul_inf U.val T,e,intervalOrder_val]

/-- Transposition preserves the index of each pair in the interval. -/
theorem intervalOrder_fpDim_div (S T : Sub) (U V : Set.Icc (S ⊓ T) S) :
    (intervalOrder S T U).val.fpDim / (intervalOrder S T V).val.fpDim =
      U.val.fpDim / V.val.fpDim := by
  rw [div_eq_div_iff (fpDim_pos _).ne' (fpDim_pos _).ne']
  apply mul_right_cancel₀ (fpDim_pos (S ⊓ T)).ne'
  rw [mul_right_comm,intervalOrder_scale,mul_assoc U.val.fpDim (intervalOrder S T V).val.fpDim,intervalOrder_scale]
  ac_rfl

end CatLib.ClosedSimpleClasses
