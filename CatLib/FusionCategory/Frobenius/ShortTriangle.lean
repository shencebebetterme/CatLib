/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:40:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.KernelPlane

/-! # The three alternate diagonals of a hexagon cannot all have rank two -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))


namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem shared_plane (size : S.card = 6) (dim : finrank ℂ B = 6)
    {a c e : S} (ae : a ≠ e) (ac : a ≠ c)
    (left : ¬ Thin (F c a)) (right : ¬ Thin (F c e))
    (hit : F c a (v a) ≠ 0) (hit' : F c e (v e) ≠ 0) :
    ∃ L : Submodule ℂ (B × ℂ),
      L = LinearMap.ker (F c a) ⊔ LinearMap.ker (F c e) ∧ L = LinearMap.ker (F c a) ⊔ Submodule.span ℂ {v a} ∧
      L = LinearMap.ker (F c e) ⊔ Submodule.span ℂ {v e} ∧
      finrank ℂ L + 1 = finrank ℂ (B × ℂ) ∧ finrank ℂ (LinearMap.ker (F c e)) + 1 = finrank ℂ L := by
  have bound (i : S) (high : ¬ Thin (F c i)) : finrank ℂ (LinearMap.ker (F c i)) + 7 ≤ 2*S.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (F c i)
    rw [finrank_prod,finrank_self] at h
    unfold Thin at high
    omega
  obtain ⟨L,la,le,h⟩ := w.enlargements size.ge (bound a left) (bound e right) hit hit'
  refine ⟨L,?_,la,le,by rw [finrank_prod,finrank_self]; omega,?_⟩
  · apply le_antisymm
    · rw [la]
      exact sup_le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (show v a ∈ LinearMap.ker (F c e) from w.support c e a ac ae))) _
    exact sup_le (la.symm ▸ le_sup_left) (le.symm ▸ le_sup_left)
  rw [le,Submodule.finrank_sup_span_singleton (show v e ∉ LinearMap.ker (F c e) from hit')]

theorem short_triangle (size : S.card = 6) (dim : finrank ℂ B = 6)
    {a b c d e f : S} (ab : CyclicGap a b) (bc : CyclicGap b c) (cd : CyclicGap c d)
    (de : CyclicGap d e) (ef : CyclicGap e f) (fa : CyclicGap f a)
    (x₁ : ¬ Thin (F a c)) (x₂ : ¬ Thin (F c e)) (x₃ : ¬ Thin (F e a)) : False := by
  have ac := CyclicGap.two w.size ab bc
  have ce := CyclicGap.two w.size cd de
  have ea := CyclicGap.two w.size ef fa
  have ad := CyclicGap.three w.size ab bc cd
  have be := CyclicGap.three w.size bc cd de
  have bd := CyclicGap.two w.size bc cd
  have fb := CyclicGap.two w.size fa ab
  have df := CyclicGap.two w.size de ef
  have ca : ¬ Thin (F c a) := by rw [w.rules.symm]; exact x₁
  have ec : ¬ Thin (F e c) := by rw [w.rules.symm]; exact x₂
  obtain ⟨L,l,la,le,ld,lc⟩ := w.shared_plane size dim ea.symm ac ca x₂
    (by rw [w.rules.symm]; exact (w.hit_next size.ge ab bc).1) (w.hit_next size.ge cd de).2
  obtain ⟨W,u,_,_,wd,_⟩ := w.shared_plane size dim ac ea.symm x₃ ec
    (w.hit_next size.ge ef fa).2 (by rw [w.rules.symm]; exact (w.hit_next size.ge cd de).1)
  rw [w.rules.symm e c] at u
  have ha : Commute (F e a) (F c a) := by
    rw [w.rules.symm e a,w.rules.symm c a]
    exact w.rules.touch _ _ _
  have hc : Commute (F e a) (F c e) := by
    rw [w.rules.symm c e]
    exact w.rules.touch _ _ _
  have choice := kernel_choice ha hc (w.rules.square _ _) l u ld wd lc
  rw [u] at choice
  have first (i : S) : T i e ∈ preservesKernel (homogeneous β) L.mkQ := by
    rw [both_swap n r i e]
    apply preserves_plane _ _ _ choice
    · exact ((touching w.ok e i a).map _).sub_right (Commute.one_right _)
    rw [w.rules.symm c e]
    exact ((touching w.ok e i c).map _).sub_right (Commute.one_right _)
  have last (i : S) : T i f ∈ preservesKernel (homogeneous β) L.mkQ := by
    by_cases h : i = a ∨ i = b
    · apply preserves_enlargement _ _ _ _ le
      · exact commute_of_separated w.ok (cd.sep de (by grind) df.symm)
      exact sub_eq_zero.mp (w.support _ _ _ (by grind) ef.ne)
    apply preserves_enlargement _ _ _ _ la
    · rw [both_swap n r c a]
      exact commute_of_separated w.ok (ab.sep bc (by grind) fb)
    exact sub_eq_zero.mp (w.support _ _ _ (by grind) fa.ne.symm)
  have mem : v b ∈ L := by
    rw [la]
    exact Submodule.mem_sup_left (w.support _ _ _ bc.ne ab.ne.symm)
  have top : L = ⊤ := by
    apply top_unique
    intro z _
    exact (Submodule.Quotient.mk_eq_zero _).mp (w.packet_span ef L.mkQ b
      ((Submodule.Quotient.mk_eq_zero _).mpr mem)
      (fun i => (preservesKernel _ _).mul_mem (first i)
        ((preservesKernel _ _).inv_mem (last i))) z)
  rw [top,finrank_top] at ld
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord
