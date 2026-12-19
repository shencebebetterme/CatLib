/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:59:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketImageDeficit

/-! # Counting the non-scalar parts on the common image -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Directions in which a motion differs from a chosen eigenvalue,
after restricting the input to X. -/
def deviations (X : Submodule ℂ W) (A : End ℂ W) (a : ℂ) :=
  X.map (A - a • (1 : End ℂ W))

theorem deviation_bound [FiniteDimensional ℂ W] (J : Finset S) (M : S → End ℂ W)
    (X : Submodule ℂ W) (a : S → ℂ)
    (zero : ∀ v ∈ X, (∀ j ∈ J, M j v = a j • v) → v = 0) :
    finrank ℂ X ≤ ∑ j : ↥J, finrank ℂ (deviations X (M j) (a j)) := by
  let L (j : ↥J) := ((M j - a j • (1 : End ℂ W)).comp X.subtype).codRestrict
    (deviations X (M j) (a j)) (fun v => ⟨v.val,v.property,rfl⟩)
  have inj : Function.Injective (LinearMap.pi L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    apply Subtype.ext
    apply zero v.val v.property
    intro j hj
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun h ⟨j,hj⟩))
  simpa only [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q)


include w pq

theorem stable_inside (U : Subrepresentation (part B N)) (L : Submodule ℂ U.toSubmodule)
    (stable : ∀ j ∈ active p q, ∀ v ∈ L, (matrices B p q U) j v ∈ L)
    {i : S} (hi : i ∈ active p q) (sub : L ≤ LinearMap.range (matrices B p q U i - 1 : End ℂ ↥U.toSubmodule)) :
    L = ⊥ := by
  have eq : L.map U.toSubmodule.subtype = ⊥ := by
    refine no_stable_image w pq _ ?stable hi ?sub
    case sub =>
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨z,rfl⟩ := sub hv
      exact ⟨z.val,rfl⟩
    rintro j hj _ ⟨v,hv,rfl⟩
    exact ⟨_,stable j hj v hv,rfl⟩
  apply bot_unique
  intro z hz
  have mem : z.val ∈ L.map U.toSubmodule.subtype := ⟨z,hz,rfl⟩
  rw [eq,Submodule.mem_bot] at mem
  exact Subtype.ext mem

theorem intersection_bound (U : Subrepresentation (part B N)) (a : S → ℂ) :
    finrank ℂ (intersection p q (matrices B p q U)) ≤ ∑ j : ↥(active p q),
      finrank ℂ (deviations (intersection p q (matrices B p q U)) ((matrices B p q U) j) (a j)) := by
  apply deviation_bound
  intro v hv eigen
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (active p q).card by
    rw [active_card pq.lt.ne]; have := w.size; omega)
  have sub : ℂ ∙ v ≤ LinearMap.range (matrices B p q U i - 1 : End ℂ ↥U.toSubmodule) := by
    simp only [intersection,Submodule.mem_iInf] at hv
    simp only [active,Finset.mem_erase] at hi
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hv i hi.2.1 hi.1)
  have eq : ℂ ∙ v = ⊥ := by
    refine stable_inside w pq U _ ?_ hi sub
    intro j hj y hy
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,eigen j hj]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact Submodule.span_singleton_eq_bot.mp eq


end CatLib.Frobenius.External.Chord.PacketTest
