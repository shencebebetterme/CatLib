/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:05:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWeightPair

/-! # The action by conjugation on packet endomorphisms -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



local notation "F" => commutant B p q
local notation "R" => T c l
local notation "G" => orderedMoving (n := n) r 1 S

theorem packet_equivariant (f : F) (g : G) (hg : g ∈ N) (v : B) :
    f.val (B.ρ g v) = B.ρ g (f.val v) :=
  on_packet (part B N) f ⟨g,hg⟩ v

theorem preserves_commutant (norm : (N).Normal) (g : G) :
    ∀ f ∈ F, B.ρ.linHom B.ρ g f ∈ F := by
  intro f hf i v
  let k := g⁻¹ * D i * g
  have hk : k ∈ N := by
    simpa only [inv_inv] using norm.conj_mem (D i) (motion_mem i) g⁻¹
  have a : g⁻¹ * D i = k * g⁻¹ := by unfold k; group
  have b : g * k = D i * g := by unfold k; group
  change B.ρ g (f (B.ρ g⁻¹ (B.ρ (D i) v))) = B.ρ (D i) (B.ρ g (f (B.ρ g⁻¹ v)))
  have move : f (B.ρ k (B.ρ g⁻¹ v)) = B.ρ k (f (B.ρ g⁻¹ v)) :=
    packet_equivariant B ⟨f,hf⟩ k hk _
  rw [← End.mul_apply (B.ρ g⁻¹),← map_mul,a,map_mul,End.mul_apply,move,
    ← End.mul_apply (B.ρ g),← map_mul,b,map_mul,End.mul_apply]

def packetAction (p q : S) (norm : (packet (n := n) r p q).Normal) :
    Representation ℂ G (commutant B p q) :=
  Subrepresentation.toRepresentation (ρ := B.ρ.linHom B.ρ)
    { toSubmodule := commutant B p q
      apply_mem_toSubmodule := fun g _ hf => preserves_commutant B norm g _ hf }

def packetPair (p q : S) : commutant B p q →ₗ[ℂ] commutant B p q →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => LinearMap.trace ℂ B (f.val * g.val))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

theorem packet_pair_invariant (norm : (N).Normal) (g : G) (f u : F) :
    packetPair B p q (packetAction B p q norm g f) (packetAction B p q norm g u) =
      packetPair B p q f u := by
  change LinearMap.trace ℂ B
    (B.ρ g * (f.val * B.ρ g⁻¹) * (B.ρ g * (u.val * B.ρ g⁻¹))) =
      LinearMap.trace ℂ B (f.val * u.val)
  have eq : B.ρ g⁻¹ * B.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [← mul_assoc, mul_assoc (B.ρ g) (f.val * B.ρ g⁻¹) (B.ρ g),mul_assoc f.val,eq,mul_one,
    ← mul_assoc,LinearMap.trace_mul_comm,← mul_assoc,← mul_assoc,eq,one_mul]

theorem packet_pair_perfect [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    (norm : (N).Normal) (f : F) (ne : f ≠ 0) :
    ∃ u : F, packetPair B p q f u ≠ 0 := by
  let : (N).Normal := norm
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  obtain ⟨u,eq,h⟩ := trace_partner (part B N) ss f.val (fun z => ne (Subtype.ext z))
    (fun g v => packet_equivariant B f g.val g.property v)
  exact ⟨⟨u,fun i v => eq ⟨D i,motion_mem i⟩ v⟩,h⟩

end CatLib.Frobenius.External.Chord.PacketTest
