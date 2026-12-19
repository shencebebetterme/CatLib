/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:07:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketInside

/-! # Independent primitive differences for every cover of the active rows -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

/-- Common fixed space for the selected motions. -/
def rowFixed (M : S → End ℂ W) (J : Finset S) : Submodule ℂ W :=
  ⨅ j ∈ J, LinearMap.ker (M j - 1)

theorem rowFixed_mem {J : Finset S} {v : W} :
    v ∈ rowFixed M J ↔ ∀ j ∈ J, M j v - v = 0 := by
  simp only [rowFixed,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply]

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) (lift : CanLift B p q M)
    {R V : Finset S} (cover : R ∪ V = active p q)
    (left : R ⊂ active p q) (right : V ⊂ active p q)
include ok size hr irr pq lift cover left right

/-- Choose an omission outside each part. The differences of the primitives
on the two parts remain independent modulo both spaces of fixed vectors. -/
theorem cover_injection {ι : Type} [Fintype ι] (e : Basis ι ℂ (invisible B)) :
    ∃ P : (ι → intertwining B p q M) →ₗ[ℂ] W,
      LinearMap.range P ≤ rowFixed M (R ∩ V) ∧
      ∀ f, P f ∈ rowFixed M R ⊔ rowFixed M V → f = 0 := by
  obtain ⟨i,hi,miss⟩ := Finset.exists_of_ssubset left
  obtain ⟨j,hj,out⟩ := Finset.exists_of_ssubset right
  simp only [active,Finset.mem_erase] at hi hj
  obtain ⟨s⟩ := hasSection B
  choose x w using fun t => witness s ok size hr irr (e.ne_zero t)
  let P : (ι → intertwining B p q M) →ₗ[ℂ] W := {
    toFun f := ∑ t, (f t).val (x t i - x t j)
    map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by rw [Finset.smul_sum]; rfl }
  have van (f : ι → intertwining B p q M) (k : S) (h : k ∈ R ∩ V) :
      M k (P f) - P f = 0 := by
    have ki : k ≠ i := fun u => miss (u ▸ (Finset.mem_inter.mp h).1)
    have kj : k ≠ j := fun u => out (u ▸ (Finset.mem_inter.mp h).2)
    change (M k - 1 : End ℂ W) (∑ t, (f t).val (x t i - x t j)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun t _ => off (w t) hj.2.1 hj.1 k kj hi.2.1 hi.1 ki (f t)
  refine ⟨P,?_,?_⟩
  · rintro _ ⟨f,rfl⟩
    exact rowFixed_mem.mpr (van f)
  intro f h
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp h
  refine family_lift ok size hr irr pq s e lift f (fun t => x t i) u ?_
  intro k hk
  rw [← cover] at hk
  rcases Finset.mem_union.mp hk with a|a
  · rw [rowFixed_mem.mp hu k a]
    have ki : k ≠ i := fun h => miss (h ▸ a)
    apply Finset.sum_eq_zero
    intro t _
    change (f t).val (B.ρ (D k) (x t i) - s.lift (e t) (D k) - x t i) = 0
    rw [← solve_step (w t) hi.2.1 hi.1 ki,sub_sub_cancel,sub_self,map_zero]
  have kj : k ≠ j := fun h => out (h ▸ a)
  have eq' : (M k - 1 : End ℂ W) (P f) = M k u - u := by
    rw [← eq,map_add,show (M k - 1 : End ℂ W) v = 0 from rowFixed_mem.mp hv k a,add_zero]
    rfl
  rw [← eq']
  change _ = (M k - 1 : End ℂ W) (∑ t, (f t).val (x t i - x t j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => (evaluation (w t) hj.2.1 hj.1 k kj i (f t)).symm


end CatLib.Frobenius.External.Chord.PacketTest
