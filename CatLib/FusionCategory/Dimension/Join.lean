/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:11:36 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.FusionCategory.SubcategoryJoin

/-! # FP dimensions of joins and intersections

The product of the two regular matrices is symmetric and is idempotent up to
scale. Its tensor-unit column has support the join and diagonal entry the
dimension of the intersection. This gives EGNO, Lemma 8.21.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "Sub" => ClosedSimpleClasses k C
local notation "u₀" => fusionUnitClass (C := C) k

/-- Simple factors suffice to detect all constituents of a join. -/
theorem mem_sup_iff_simple_product (S T : Sub) (i : I) : (S ⊔ T).mem i ↔
    ∃ a b : I, S.mem a ∧ T.mem b ∧ 0 < fusionMultiplicity k a.rep b.rep i.rep :=
  S.mem_sup_iff_simple_product_of_commute T (fun i j _ _ => ⟨β_ i.rep j.rep⟩) i

theorem regularProduct_column_pos_iff (S T : Sub) (i : I) :
    0 < (S.regularMatrix k * T.regularMatrix k) i u₀ ↔ (S ⊔ T).mem i :=
  S.regularProduct_column_pos_iff_of_commute T (fun i j _ _ => ⟨β_ i.rep j.rep⟩) i

/-- The product of the FP dimensions of two braided fusion subcategories is the
product of the dimensions of their join and intersection. -/
theorem fpDim_mul_eq_sup_mul_inf (S T : Sub) :
    S.fpDim * T.fpDim = (S ⊔ T).fpDim * (S ⊓ T).fpDim :=
  S.fpDim_mul_eq_sup_mul_inf_of_commute T (fun i j _ _ => ⟨β_ i.rep j.rep⟩)

end CatLib.ClosedSimpleClasses
