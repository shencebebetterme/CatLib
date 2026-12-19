/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:54:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSectors

/-! # Splitting packet equations along the two commuting sides -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable {c : S}

theorem sides (ok : S ⊆ Finset.Icc 1 n) (gap : CyclicGap p q) (c i : S) :
    if Separated c p i q then Commute (T c p) (D i) else Commute (T c q) (D i) := by
  have opt : Separated c p i q ∨ Separated c q i p := by
    unfold Separated
    rcases gap with g|⟨_,h⟩
    · have := g.out c
      have := g.out i
      have := g.lt
      grind
    have := h c
    have := h i
    grind
  unfold packetStep
  split
  · exact (commute_of_separated ok (by unfold Separated; grind)).mul_right
      (commute_of_separated ok (by assumption)).inv_right
  exact (commute_of_separated ok (opt.resolve_left (by assumption))).mul_right
    (commute_of_separated ok (by unfold Separated; grind)).inv_right

/-- Each row can use the discrepancy on a commuting side. The shared
motion already fixes the twice averaged primitive. -/
def side (c p q i : S) : (W × W) →ₗ[ℂ] W :=
  if i = c then 0 else if Separated c p i q
    then LinearMap.fst ℂ W W else LinearMap.snd ℂ W W

variable {B} {b : cocycles₁ B} {x : S → B}

theorem split_solution (w : WindowWitness B b x) (gap : CyclicGap p q) (hc : c ∈ active p q) :
    ∃ z : B, ∃ v ∈ sectors B c p q, ∀ i : S,
      transform b (D i) (z + side c p q i v) = z + side c p q i v := by
  simp only [active,Finset.mem_erase] at hc
  obtain ⟨z,v,mem,fix,h⟩ := packet_split w hc.2.1 hc.1
  refine ⟨z,v,mem,fun i => ?_⟩
  by_cases e : i = c
  · subst i
    rw [side,ite_eq_left rfl,LinearMap.zero_apply,add_zero,fix]
  rw [side,ite_eq_right e]
  have co := sides (r := r) w.ok gap c i
  split <;> rename_i hside
  · rw [ite_eq_left hside] at co
    exact (h i e).1 co
  rw [ite_eq_right hside] at co
  exact (h i e).2 co

/-- Pairs whose row corrections can be replaced by a single correction. -/
def adjustable (c p q : S) (M : S → End ℂ W) : Submodule ℂ (W × W) where
  carrier := {u | ∃ t : W, ∀ i ∈ active p q,
    M i (side c p q i u) - side c p q i u = M i t - t}
  zero_mem' := ⟨0,fun i _ => by simp⟩
  add_mem' := by
    rintro u v ⟨t,ht⟩ ⟨z,hz⟩
    exact ⟨t+z,fun i hi => by
      simp only [map_add,add_sub_add_comm,ht i hi,hz i hi]⟩
  smul_mem' := by
    rintro a u ⟨t,ht⟩
    exact ⟨a • t,fun i hi => by rw [map_smul,map_smul,← smul_sub,ht i hi,map_smul,smul_sub]⟩

theorem side_map (c p q i : S) (f : B →ₗ[ℂ] W) (v : B × B) :
    side c p q i (f.prodMap f v) = f (side c p q i v) := by
  unfold side
  split
  · simp
  split <;> rfl

theorem step_delta (b : cocycles₁ B) (g : orderedMoving (n := n) r 1 S)
    (z u : B) (e : transform b g (z+u) = z+u) :
    transform b g z - z = -(B.ρ g u - u) := by
  have eq := difference b g (z+u) z
  rw [e,add_sub_cancel_left] at eq
  rw [← eq]
  abel

end CatLib.Frobenius.External.Chord.PacketTest
