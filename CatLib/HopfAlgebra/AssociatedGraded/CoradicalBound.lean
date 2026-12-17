/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:02:31 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Coradical
public import CatLib.HopfAlgebra.AssociatedGraded.TensorAlgebra

/-! # Every coalgebra filtration contains the coradical in degree zero

A functional vanishing in degree zero lowers the filtration under the
regular action. On a simple submodule, any nonzero image generates the
whole submodule. Descent therefore forces every such functional to vanish
on all simple submodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open WithConv Coalgebra TensorProduct Coradical finiteRational
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  (p : SplitGrading k C) [p.IsFilteredCoalgebra]

local notation "D" => WithConv (C →ₗ[k] k)
attribute [local instance] Coradical.regularModule Coradical.regularTower

theorem act_mem_stage (a : D) {n : ℕ} {x : C} (hx : x ∈ p.stage n) :
    a • x ∈ p.stage n := by
  change contract C a.ofConv (comul x) ∈ p.stage n
  refine p.tensor_stage_induction p (p.comul_filtered n x hx) ?_ ?_ ?_ ?_
  · rintro i j rfl y hy z hz
    rw [contract_tmul]
    exact Submodule.smul_mem _ _ (p.stage_mono (Nat.le_add_right _ _) hy)
  · simp
  · intro _ _ u v; rw [map_add]; exact Submodule.add_mem _ u v
  · intro r _ h; rw [map_smul]; exact Submodule.smul_mem _ r h

theorem act_mem_prev (a : D) (ha : ∀ x ∈ p.part 0, a.ofConv x = 0)
    {n : ℕ} {x : C} (hx : x ∈ p.stage (n+1)) : a • x ∈ p.stage n := by
  change contract C a.ofConv (comul x) ∈ p.stage n
  refine p.tensor_stage_induction p (p.comul_filtered _ _ hx) ?_ ?_ ?_ ?_
  · intro i j h y hy z hz
    rw [contract_tmul]
    by_cases hj : j = 0
    · subst j
      rw [p.stage_zero] at hz
      rw [ha z hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (p.stage_mono (show i ≤ n by omega) hy)
  · simp
  · intro _ _ u v; rw [map_add]; exact Submodule.add_mem _ u v
  · intro r _ h; rw [map_smul]; exact Submodule.smul_mem _ r h

theorem mem_jacobson_of_vanishes (a : D) (ha : ∀ x ∈ p.part 0, a.ofConv x = 0) :
    a ∈ Ring.jacobson D := by
  apply mem_jacobson_of_vanishes_on_simples
  intro W hs x hx
  obtain ⟨n, hn⟩ := p.exhaustive x
  induction n with
  | zero => rw [p.stage_zero] at hn; exact ha x hn
  | succ n ih =>
    by_contra h
    let y : W := a • (⟨x, hx⟩ : W)
    have hy : y ≠ 0 := by
      intro he
      have hz : a • x = (0 : C) := congrArg Subtype.val he
      apply h
      have h₁ := eval_smul (1 : D) a x
      rw [hz, map_zero, one_mul] at h₁
      exact h₁.symm
    obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective D hy (⟨x, hx⟩ : W)
    have eq : b • (a • x) = x := congrArg Subtype.val hb
    exact h (ih (eq ▸ p.act_mem_stage b (p.act_mem_prev a ha hn)))

theorem coradical_le : coalgebraCoradicalFiltration k C 0 ≤ p.part 0 := by
  intro x hx
  rw [mem_coalgebraCoradicalFiltration, zero_add, Submodule.pow_one] at hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  exact hx (toConv f) (p.mem_jacobson_of_vanishes _ ((Submodule.mem_dualAnnihilator f).mp hf))

/-- The same grading on the associated graded type. -/
def onGraded : SplitGrading k p.Graded := ⟨p.summand, p.internal⟩

instance onGraded_isFilteredCoalgebra : p.onGraded.IsFilteredCoalgebra where
  comul_filtered := filtered_of_homogeneous _ _ (p.gr_homogeneous _ (comul (R := k)))

theorem graded_coradical_le : coalgebraCoradicalFiltration k p.Graded 0 ≤ p.summand 0 :=
  p.onGraded.coradical_le

end CatLib.SplitGrading
