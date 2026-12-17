/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:17:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionTraces

/-! # Trace descent on the common space of the three arms

Move nonempty words from the central vertex to the sum of the arm
spaces by cyclicity of trace. Reflection changes a block row by a
scalar multiple of the corresponding coordinate projection. In a
word this projection either disappears or annihilates the next row.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Frame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

def project (W : Fin 3 → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (i : Fin 3) : End ℂ (∀ j, W j) := (LinearMap.single ℂ W i).comp (LinearMap.proj i)

def leg (i : Fin 3) : V →ₗ[ℂ] (∀ j, W j) := (LinearMap.single ℂ W i).comp (F.v i)

def block (i : Fin 3) : End ℂ (∀ j, W j) := (F.leg i).comp F.row

theorem block_apply (i t) : F.block i t = Pi.single i (F.v i (F.row t)) := rfl

theorem row_leg (i x) : F.row (F.leg i x) = F.D i x := F.row_single i _

theorem row_word (l) (t) : F.row (word F.block l t) = word F.D l (F.row t) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F.row (F.leg i (F.row (word F.block l t))) = F.D i (word F.D l (F.row t))
    rw [row_leg,ih]

theorem project_block (i j) :
    project W i * F.block j = if i = j then F.block j else 0 := by
  apply LinearMap.ext
  intro t
  change Pi.single i (F.block j t i) = _
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,block_apply,Pi.single_eq_same]
  rw [ite_eq_right e,block_apply,Pi.single_eq_of_ne e,Pi.single_zero,LinearMap.zero_apply]

theorem row_reflect (nq : q ≠ 0) (t : ∀ i, W i) :
    ((F.reflect nq).row t).val = q⁻¹ • (F.col (F.row t) - (q-1) • t) := by
  change (∑ i, F.liftArm i (t i)).val = _
  rw [Submodule.coe_sum]
  simp only [lift_val,← Finset.smul_sum,Finset.sum_sub_distrib,← map_sum,
    LinearMap.sum_single_apply]
  rfl

theorem change_block (nq : q ≠ 0) (i) :
    F.block i = q • (F.reflect nq).block i + (q-1) • project W i := by
  apply LinearMap.ext
  intro t
  rw [block_apply,LinearMap.add_apply,LinearMap.smul_apply,block_apply,LinearMap.smul_apply]
  change _ = q • (LinearMap.single ℂ W i (((F.reflect nq).row t).val i)) +
    (q-1) • (LinearMap.single ℂ W i (t i))
  rw [← map_smul,← map_smul,← map_add,row_reflect,Pi.smul_apply,smul_inv_smul₀ nq,
    Pi.sub_apply,Pi.smul_apply,sub_add_cancel]
  rfl

variable [∀ i, FiniteDimensional ℂ (W i)]

theorem trace_project (i) : IsIntegral ℤ (LinearMap.trace ℂ _ (project W i)) := by
  unfold project
  rw [LinearMap.trace_comp_comm',LinearMap.proj_comp_single_same,LinearMap.trace_id]
  exact isIntegral_natCast _

variable [FiniteDimensional ℂ V]

theorem trace_block (i l) :
    LinearMap.trace ℂ _ (word F.block (i::l)) = LinearMap.trace ℂ _ (word F.D (i::l)) := by
  change LinearMap.trace ℂ _ ((F.leg i).comp (F.row.comp (word F.block l))) = _
  rw [LinearMap.trace_comp_comm',word_cons,LinearMap.trace_mul_comm]
  congr 1
  apply LinearMap.ext
  intro x
  exact (F.row_word l (F.leg i x)).trans (congrArg (word F.D l) (F.row_leg i x))

theorem traces_iff : Traces F.block ↔ Traces F.D := by
  constructor
  · rintro h (_|⟨i,l⟩)
    · rw [word_nil,LinearMap.trace_one]; exact isIntegral_natCast _
    rw [← trace_block]
    exact h _
  · rintro h (_|⟨i,l⟩)
    · rw [word_nil,LinearMap.trace_one]; exact isIntegral_natCast _
    rw [trace_block]
    exact h _

theorem descent (hq : IsOfFinOrder q)
    (h : Traces (pair (F.reflect (root_ne hq)).X (F.reflect (root_ne hq)).T)) :
    Traces (pair F.X F.T) := by
  let G := F.reflect (root_ne hq)
  have hb : Traces G.block := G.traces_iff.mpr ((G.pair_iff (root_inv hq)).mp h)
  apply (F.pair_iff hq).mpr
  apply F.traces_iff.mp
  intro l
  suffices ∀ r, IsIntegral ℤ (LinearMap.trace ℂ _ (word F.block l * word G.block r)) by
    simpa using this []
  induction l with
  | nil => intro r; simpa using hb r
  | cons i l ih =>
    intro r
    have aux : IsIntegral ℤ
        (LinearMap.trace ℂ _ (project W i * (word F.block l * word G.block r))) := by
      have t := ih r
      cases l with
      | nil =>
        rw [word_nil,one_mul] at t ⊢
        cases r with
        | nil => rw [word_nil,mul_one]; exact trace_project _
        | cons j r =>
          rw [word_cons,← mul_assoc,project_block]
          split
          · exact t
          · rw [zero_mul,map_zero]; exact isIntegral_zero
      | cons j l =>
        rw [word_cons,mul_assoc,← mul_assoc,project_block]
        split
        · rw [← mul_assoc]; exact t
        · rw [zero_mul,map_zero]; exact isIntegral_zero
    rw [word_cons,mul_assoc,F.change_block (root_ne hq) i,add_mul,smul_mul_assoc,smul_mul_assoc,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine IsIntegral.add ((root_integral hq).mul ?_)
      (((root_integral hq).sub isIntegral_one).mul aux)
    rw [LinearMap.trace_mul_comm,mul_assoc,← word_last G.block]
    exact ih _

end Frame

end CatLib.Frobenius.Reflection
