/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:24:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorFamily

/-! # Rank tests for a single omitted motion on any packet quotient -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W}
local notation "L" => intertwining B p q M
local notation "J" => errorShift M p q i

def errorSpan (p q i : S) (M : S → End ℂ W)
    (U : Submodule ℂ (intertwining B p q M)) : Submodule ℂ W :=
  ⨆ f : U, (errorSpace B p q i).map f.val.val

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hi : i ∈ active p q)
    (lift : CanLift B p q M)

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] in
theorem ErrorIndependent.injects {ι : Type} [Fintype ι] {v : ι → B}
    (h : ErrorIndependent B p q i M v) (U : Submodule ℂ L) (Z : Submodule ℂ W)
    (mem : ∀ t, ∀ f : U, f.val.val (v t) ∈ Z) :
    ∃ F : (ι → U) →ₗ[ℂ] Z.map (J).mkQ, Function.Injective F := by
  let F : (ι → U) →ₗ[ℂ] W := {
    toFun f := ∑ t, (f t).val.val (v t)
    map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum] }
  have inside (f : ι → U) : (J).mkQ (F f) ∈ Z.map (J).mkQ :=
    ⟨F f,Submodule.sum_mem _ fun t _ => mem t (f t),rfl⟩
  refine ⟨((J).mkQ.comp F).codRestrict _ inside,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro f hf
  have eq : (J).mkQ (F f) = 0 := congrArg Subtype.val hf
  have zero := h (fun t => (f t).val) ((Submodule.Quotient.mk_eq_zero _).mp eq)
  exact funext fun t => Subtype.ext (congrFun zero t)

private theorem count_maps {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] {k : ℕ}
    {F : (Fin k → X) →ₗ[ℂ] Y} (inj : Function.Injective F) :
    k * finrank ℂ X ≤ finrank ℂ Y := by
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective inj

include ok size hr irr pq hi lift

theorem error_rank (U : Submodule ℂ L) (Z : Submodule ℂ W)
    (mem : ∀ v ∈ errorSpace B p q i, ∀ f : U, f.val.val v ∈ Z) :
    finrank ℂ (invisible B) * finrank ℂ U ≤ finrank ℂ (Z.map (J).mkQ) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨v,hv,h⟩ := error_family ok size hr irr pq hi (finBasis ℂ (invisible B))
  obtain ⟨F,inj⟩ := (h M lift).injects U Z (fun t => mem (v t) (hv t))
  exact count_maps (X := ↥U) (k := finrank ℂ (invisible B)) inj

theorem error_span_rank (U : Submodule ℂ L) :
    finrank ℂ (invisible B) * finrank ℂ U ≤
      finrank ℂ ((errorSpan B p q i M U).map (J).mkQ) := by
  apply error_rank ok size hr irr pq hi lift
  intro v hv f
  exact (le_iSup (fun g : U => (errorSpace B p q i).map g.val.val) f)
    (show f.val.val v ∈ (errorSpace B p q i).map f.val.val from ⟨v,hv,rfl⟩)


end CatLib.Frobenius.External.Chord.PacketTest
