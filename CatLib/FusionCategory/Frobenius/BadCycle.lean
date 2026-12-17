/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:23:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShiftedTraces

/-! # A nonintegral triangle of rank-one maps in dimension three -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

structure BadCycle (S : Set M) (A B C : M) : Prop where
  dim : finrank ℂ V ≤ 3
  rank : ∀ T ∈ S, RankOneOrZero T
  two : Tests S 2
  a : A ∈ S
  b : B ∈ S
  c : C ∈ S
  bad : ¬ IsIntegral ℤ (tr (A * (B * C)))

namespace BadCycle
variable {S : Set (End ℂ V)} {A B C : End ℂ V} (h : BadCycle S A B C)

omit [FiniteDimensional ℂ V] in
include h in
theorem rot : BadCycle S B C A :=
  ⟨h.dim,h.rank,h.two,h.b,h.c,h.a,by rw [← mul_assoc,LinearMap.trace_mul_comm]; exact h.bad⟩

include h

theorem total (U : Submodule ℂ V) (a : ∀ x, A x ∈ U) (b : ∀ x, B x ∈ U)
    (c : ∀ x, C x ∈ U) : U = ⊤ := by
  have rank : ∀ T ∈ [A,B,C], RankOneOrZero T := by
    simp only [List.forall_mem_cons]
    exact ⟨h.rank A h.a,h.rank B h.b,h.rank C h.c,by simp⟩
  have le := rank_one_span A [B,C] rank
    (fun l sub len => h.two l (fun T ht => by
      have e := sub T ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl
      · exact h.a
      · exact h.b
      exact h.c) len)
    (by simpa only [List.prod_cons,List.prod_nil,mul_one] using h.bad)
    U (by simp [a,b,c])
  exact Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le (h.dim.trans le))

theorem reversed : tr (A * (B * C)) ≠ tr (A * (C * B)) := by
  intro e
  have pair (X Y : M) (hx : X ∈ S) (hy : Y ∈ S) : IsIntegral ℤ (tr (X*Y)) := by
    simpa using h.two [X,Y] (by simp [hx,hy]) (by simp)
  have prod : tr (A * (B * C)) * tr (A * (C * B)) =
      tr (A*B) * tr (B*C) * tr (C*A) := by
    obtain ⟨x,f,rfl⟩ := h.rank _ h.a
    obtain ⟨y,g,rfl⟩ := h.rank _ h.b
    obtain ⟨z,k,rfl⟩ := h.rank _ h.c
    simp only [product_form,LinearMap.trace_smulRight,LinearMap.comp_apply,
      LinearMap.smulRight_apply,map_smul,smul_eq_mul]
    ring
  apply h.bad
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  rw [← e] at prod
  rw [sq]
  exact prod.symm ▸ ((pair A B h.a h.b).mul (pair B C h.b h.c)).mul (pair C A h.c h.a)

theorem noncommute : ¬ Commute A B := by
  intro e
  apply h.reversed
  rw [← mul_assoc,e.eq,mul_assoc,LinearMap.trace_mul_comm,mul_assoc]

omit h in
private theorem annihilate {P : M} (ra : RankOneOrZero A) (rp : RankOneOrZero P)
    (ab : ¬ Commute A B) (pa : Commute P A) (pb : Commute P B) : P*A = 0 := by
  by_contra ne
  have l := (rank_one_commuting rp ra pa).resolve_left ne
  have r := (rank_one_commuting ra rp pa.symm).resolve_left (by rwa [← pa.eq])
  have nz : tr P ≠ 0 := by
    intro e
    rw [e,zero_smul] at r
    exact ne (pa.eq.trans r)
  have eq : A = (tr P)⁻¹ • tr A • P := by
    rw [← l,pa.eq,r,inv_smul_smul₀ nz]
  exact ab (eq.symm ▸ (pb.smul_left _).smul_left _)

theorem kill {P : M} (rp : RankOneOrZero P)
    (pa : Commute P A) (pc : Commute P C) : P*A = 0 ∧ P*C = 0 :=
  ⟨annihilate (h.rank _ h.a) rp (fun e => h.rot.rot.noncommute e.symm) pa pc,
    annihilate (h.rank _ h.c) rp h.rot.rot.noncommute pc pa⟩

end BadCycle
end CatLib.Frobenius.RankOneUpdate
