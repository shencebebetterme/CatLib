/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:05:49 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Fusion
public import CatLib.FusionRing.Table.Laws

/-! # The numbered Tambara–Yamagami fusion table -/

@[expose] public section
namespace CatLib.TambaraYamagami

/-- The fusion table in a chosen ordering of the simple labels. -/
def table {n : ℕ} {A : Type*} [AddGroup A] [DecidableEq A] (e : Fin n ≃ Label A) :
    FusionTable n := fun i j k => fusion (e i) (e j) (e k)

variable {A : Type*} [AddGroup A]

/-- Inversion dualizes a group label, and the distinguished label is self-dual. -/
def dual : Label A → Label A
  | .grp a => .grp (-a)
  | .duality => .duality

@[simp] theorem dual_dual (x : Label A) : dual (dual x) = x := by
  cases x <;> simp [dual]

variable [DecidableEq A]

theorem fusion_unit_coeff (x y : Label A) :
    fusion x y (.grp 0) = if dual x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [dual, neg_eq_iff_add_eq_zero]

theorem fusion_dual (x y z : Label A) : fusion x y z = fusion (dual y) (dual x) (dual z) := by
  cases x <;> cases y <;> cases z <;> simp [dual, ← neg_add_rev]

/-- Every numbering transports the fusion, unit and duality rules to CatLib's table laws. -/
theorem table_laws {n : ℕ} [Fintype A] (e : Fin n ≃ Label A) :
    (table e).Laws (e.symm (.grp 0)) (fun i => e.symm (dual (e i))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    simp [table, fusion_grp_zero_left]
  · intro i k
    simp [table, fusion_grp_zero_right]
  · intro i
    simp
  · intro i j
    simp [table, fusion_unit_coeff, Equiv.symm_apply_eq]
  · intro i j k
    simpa [table] using fusion_dual (e i) (e j) (e k)
  · intro i j k l
    simpa only [table, ← e.sum_comp, mul_comm (fusion (e i) _ (e l))] using
      fusion_assoc (e i) (e j) (e k) (e l)

end CatLib.TambaraYamagami
