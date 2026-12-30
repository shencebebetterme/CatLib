/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:04:36 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.RotationCube
public import CatLib.FusionCategory.NearGroup.Intertwiners

/-! # Vacuum traces from the four-exceptional pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
variable [Fintype G]

omit [Fintype M] in
theorem sum_labels (f : I → k) : (∑ y, f y) = f X + ∑ g, f (ℓ g) := by
  have eq : Finset.univ = insert X (Finset.univ.image S.line) := by
    ext a
    simpa only [Finset.mem_univ,Finset.mem_insert,Finset.mem_image,true_and,true_iff,eq_comm]
      using S.cover a
  rw [eq,Finset.sum_insert,Finset.sum_image S.inj.injOn]
  simp [S.ne]

local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "t" => S.cross R 0 0

variable {S R} (h : S.Normal R)
include h

theorem Normal.raw_trace (vac : S.cross R 0 0 ≠ 0) (a : G) :
    (S.cup R a * J * Wᵀ).trace + (∑ g, S.cross R a g * t) =
      if a = 0 then 1 else 0 := by
  have eq := R.pentagon_slots X X X X (ℓ 0) (ℓ a) X (ℓ 0) X u u u u u u
  rw [S.sum_labels] at eq
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg,S.sum_gx] at eq
  have short : (N.slotSum (ℓ a) (ℓ 0) (ℓ 0) fun v =>
      R.F (ℓ a) X X (ℓ 0) (X,u,u) (ℓ 0,u,v) *
      R.F X X (ℓ 0) (ℓ 0) (ℓ a,u,v) (X,u,u)) = if a = 0 then 1 else 0 := by
    by_cases e : a = 0
    · subst a
      rw [N.slotSum_single (i := u) (fun i => by simp [S.gg]),ite_eq_left rfl]
      simpa only [NearGroup.gXX,NearGroup.XXg,sub_self] using
        (show S.gXX R 0 0 * S.XXg R 0 0 = 1 by rw [h.gXX,h.XXg,mul_one])
    simp [Rules.slotSum,S.gg,S.line_eq,e,Ne.symm e]
  rw [short] at eq
  change (∑ w, ∑ q, ∑ v, S.cup R a w q * J q v * W w v) +
      (∑ g, S.cross R a g * S.XgX R g 0 * S.cross R g 0) = _ at eq
  simp only [h.mixed vac,S.gXg_zero,mul_one,h.cross_right_zero] at eq
  refine Eq.trans (congrArg (· + _) ?_) eq
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Normal.trace_cube (vac : S.cross R 0 0 ≠ 0) :
    t * (J ^ 3).trace + Fintype.card G * t ^ 2 = 1 := by
  have e := h.raw_trace vac 0
  rw [S.vacuum_trace R vac,ite_eq_left rfl] at e
  simpa only [h.cross_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq] using e

end CatLib.FusionMultiplicity.NearGroup
