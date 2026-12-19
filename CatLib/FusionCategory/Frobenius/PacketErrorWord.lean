/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:26:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorAction

/-! # Transferring linear relations among noncommuting words -/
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
local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i
local notation "A" => commutant B p q

local notation "J" => errorShift (fun j : S => B.ρ (D j)) p q i

def wordSum {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) (s : Finset K) (a : K → ℂ) : End ℂ V :=
  ∑ g ∈ s, a g • ρ g.val

private theorem word_apply {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) (s : Finset K) (a : K → ℂ) (v : V) :
    wordSum ρ K s a v = ∑ g ∈ s, a g • ρ g.val v := by
  simp only [wordSum,LinearMap.sum_apply,LinearMap.smul_apply]

theorem error_word (norm : (N).Normal) (s : Finset H) (a : H → ℂ)
    (f : A) (v : B) (hv : v ∈ errorSpace B p q i) :
    (wordSum (packetAction B p q norm) H s a f).val v = wordSum B.ρ H s a (f.val v) := by
  let E : A →ₗ[ℂ] B := (LinearMap.applyₗ (R := ℂ) v).comp (A).subtype
  change E (wordSum _ _ _ _ f) = _
  rw [word_apply,word_apply,map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul]
  exact congrArg (a g • ·) (error_action B norm g f v hv)

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hi : i ∈ active p q)
include ok size hr irr pq hi

theorem word_rank (norm : (N).Normal) (s : Finset H) (a : H → ℂ) :
    finrank ℂ (invisible B) * finrank ℂ (LinearMap.range (wordSum (packetAction B p q norm) H s a)) ≤
      finrank ℂ ((LinearMap.range (wordSum B.ρ H s a)).map (J).mkQ) :=
  error_operator_rank ok size hr irr pq hi _ _ (error_word B norm s a)

/-- A linear combination vanishing modulo shifts on the original representation
must vanish identically on the packet commutant if a class is missed. -/
theorem detect_word (norm : (N).Normal) (s : Finset H) (a : H → ℂ)
    (small : LinearMap.range (wordSum B.ρ H s a) ≤ J)
    (ne : wordSum (packetAction B p q norm) H s a ≠ 0) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have hit := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp ne)
  have zero : (LinearMap.range (wordSum B.ρ H s a)).map (J).mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (small hx)
  have bound := word_rank ok size hr irr pq hi norm s a
  rw [zero,finrank_bot] at bound
  exact (Nat.mul_pos pos hit).not_ge bound


end CatLib.Frobenius.External.Chord.PacketTest
