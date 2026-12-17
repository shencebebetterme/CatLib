/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:38:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedConstituents

/-! # Centralizers of rank-three twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Reflection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

def Scalar (A : M) : Prop := ∃ z : ℂ, A = z • 1

theorem central_iff {A B : M} : A ∈ central B ↔ Commute A B :=
  ⟨fun h => LinearMap.ext h,fun h => LinearMap.congr_fun h.eq⟩

variable [FiniteDimensional ℂ V]

theorem small_centralizer {A : M} (d : finrank ℂ V ≤ 3) (a : cyclotomic A)
    (h : ¬ ScalarPlusRankOne A) : cent A ≤ 3 := by
  apply (cent_bound A 1 _).trans (by simpa using d)
  intro z
  by_contra! big
  unfold mult at big
  have ne := mt Submodule.finrank_eq_zero.mpr (Nat.ne_of_gt (show 0 <
    finrank ℂ (LinearMap.ker (A - z • 1)) by omega))
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨m,hm,e⟩ := (a _ v nv (mem_shift.mp hv)).exists_pow_eq_one
  have := LinearMap.finrank_range_add_finrank_ker (A - z • 1)
  obtain ⟨u,f,eq⟩ := factor (A - z • 1) (by omega)
  exact h ⟨z,m,u,f,hm,e,by rw [← eq,add_sub_cancel]⟩

/-- A noncommuting pair in the centralizer would give a strict chain
starting with the scalar line and ending in dimension at least four. -/
theorem regular_commute {A X Y : M} (d : finrank ℂ V ≤ 3) (a : cyclotomic A)
    (ns : ¬ Scalar A) (h : ¬ ScalarPlusRankOne A) (ax : Commute A X) (ay : Commute A Y) :
    Commute X Y := by
  by_contra xy
  let U := central A
  let W := U ⊓ central X
  let L := W ⊓ central Y
  have one : (1 : M) ≠ 0 := by
    intro e
    exact ns ⟨0,by rw [zero_smul]; exact (mul_one A).symm.trans (by rw [e,mul_zero])⟩
  have sub : Submodule.span ℂ {(1 : M)} < L := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
    · exact ⟨⟨central_iff.mpr (Commute.one_left _),central_iff.mpr (Commute.one_left _)⟩,
        central_iff.mpr (Commute.one_left _)⟩
    intro e
    have m : A ∈ L := ⟨⟨central_iff.mpr (Commute.refl _),central_iff.mpr ax⟩,central_iff.mpr ay⟩
    rw [← e,Submodule.mem_span_singleton] at m
    exact ns ⟨_,m.choose_spec.symm⟩
  have step : L < W := lt_of_le_of_ne inf_le_left (fun e =>
    xy (central_iff.mp ((show W ≤ central Y from inf_eq_left.mp e)
      ⟨central_iff.mpr ax.symm,central_iff.mpr (Commute.refl _)⟩)))
  have step' : W < U := lt_of_le_of_ne inf_le_left (fun e =>
    xy (central_iff.mp ((show U ≤ central X from inf_eq_left.mp e) (central_iff.mpr ay.symm))).symm)
  have r := Submodule.finrank_lt_finrank_of_lt sub
  rw [finrank_span_singleton one] at r
  have := Submodule.finrank_lt_finrank_of_lt step
  have := Submodule.finrank_lt_finrank_of_lt step'
  have : finrank ℂ U ≤ 3 := small_centralizer d a h
  omega

end CatLib.Frobenius.RankOneUpdate
