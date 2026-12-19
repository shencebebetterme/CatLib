/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:22:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorSpace

/-! # Independence of omitted errors modulo changes of the primitive -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i
local notation "A" => commutant B p q

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}
    {ι : Type} [Fintype ι]

/-- The vectors remain independent after arbitrary packet projections, even
allowing a different coefficient map on each class and one joint shift. -/
def ErrorIndependent (p q i : S) (M : S → End ℂ W) (v : ι → B) : Prop :=
  ∀ f : ι → intertwining B p q M, (∑ t, (f t).val (v t)) ∈ errorShift M p q i → f = 0

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hi : i ∈ active p q)
    (s : Defect.Section B) (e : Basis ι ℂ (invisible B))

include ok size hr irr pq hi s e

theorem error_independent (x : ι → S → B)
    (w : ∀ t, WindowWitness B (s.lift (e t)) (x t)) (lift : CanLift B p q M) :
    ErrorIndependent B p q i M (fun t => omissionError B (s.lift (e t)) (x t) p q i) := by
  intro f h
  rw [errorShift,Submodule.mem_map] at h
  obtain ⟨v,fix,sum⟩ := h
  apply family_lift ok size hr irr pq s e lift f (fun t => x t i) v
  intro j hj
  by_cases eq : j = i
  · subst j
    exact sum.symm
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply] at fix
  rw [fix j (Finset.mem_erase.mpr ⟨eq,hj⟩)]
  simp only [active,Finset.mem_erase] at hi
  apply Finset.sum_eq_zero
  intro t _
  change (f t).val (B.ρ _ _ - s.lift (e t) _ - _) = 0
  rw [← solve_step (w t) hi.2.1 hi.1 eq,sub_sub_cancel,sub_self,map_zero]

omit s in
theorem error_family :
    ∃ v : ι → B, (∀ t, v t ∈ errorSpace B p q i) ∧
      ∀ {U : Type} [AddCommGroup U] [Module ℂ U] (F : S → End ℂ U),
        CanLift B p q F → ErrorIndependent B p q i F v := by
  obtain ⟨s⟩ := hasSection B
  choose x w using fun t => witness s ok size hr irr (e.ne_zero t)
  exact ⟨_,fun t => omission_mem (w t),fun _ lift =>
    error_independent ok size hr irr pq hi s e x w lift⟩


end CatLib.Frobenius.External.Chord.PacketTest
