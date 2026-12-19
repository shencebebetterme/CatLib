/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:30:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketParameterGluing

public import CatLib.FusionCategory.Frobenius.PacketErrorWord

/-! # Simultaneous separation for every gap using the same fan parameter -/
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

/-- A single parameter survives every packet projection. The target can
be any simple quotient, or more generally any system admitting lifts. -/
def Survives (i : S) (v : B) : Prop :=
  ∀ p q : S, Gap p q → i ∈ active p q →
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W), CanLift B p q M →
      ∀ f : intertwining B p q M,
        f.val ((B.ρ (packetStep n r p q i) - 1) v) ∈ errorShift M p q i → f = 0

def CommonParameter : Prop :=
  ∀ i : S, ∃ v ∈ parameters B i, v ∉ adjustments B i ∧ Survives B i v

variable {B} [FiniteDimensional ℂ B] {ι : Type} [Fintype ι]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (e : Basis ι ℂ (invisible B))
include ok size hr irr

include e in
theorem parameter_family (i : S) :
    ∃ v : ι → B, (∀ t, v t ∈ parameters B i ∧ v t ∉ adjustments B i) ∧
      ∀ p q : S, Gap p q → i ∈ active p q →
        ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W),
          CanLift B p q M →
            ErrorIndependent B p q i M (fun t => (B.ρ (packetStep n r p q i) - 1) (v t)) := by
  obtain ⟨s⟩ := hasSection B
  choose x w using fun t => witness s ok size hr irr (e.ne_zero t)
  choose y hy using fun t => incident_primitive (w t) i
  refine ⟨fun t => x t i - y t,fun t => ⟨parameter_mem (w t) (hy t),fun h =>
    (w t).fail ((glue_iff (away_primitive (w t) i) (hy t)).mp h)⟩,?_⟩
  intro p q pq hi W _ _ M lift
  have eq : (fun t => (B.ρ (packetStep n r p q i) - 1) (x t i - y t)) =
      fun t => omissionError B (s.lift (e t)) (x t) p q i :=
    funext fun t => error_formula (hy t)
  rw [eq]
  exact error_independent ok size hr irr pq hi s e x w lift

theorem common_parameter (ne : invisible B ≠ ⊥) : CommonParameter B := by
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr ne
  let t : Fin (finrank ℂ (invisible B)) := ⟨0,pos⟩
  intro i
  obtain ⟨v,hv,all⟩ := parameter_family ok size hr irr (finBasis ℂ (invisible B)) i
  refine ⟨v t,(hv t).1,(hv t).2,?_⟩
  intro p q pq hi W _ _ M lift f hit
  let g := fun j : Fin (finrank ℂ (invisible B)) => if j = t then f else 0
  have zero : g = 0 := by
    apply all p q pq hi M lift g
    rw [Finset.sum_eq_single t]
    · simpa only [g,ite_true] using hit
    · intro j _ hj
      simp [g,hj]
    simp
  simpa [g] using congrFun zero t

theorem detect_no_parameter (h : ¬ CommonParameter B) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  exact h (common_parameter ok size hr irr (missed w))


end CatLib.Frobenius.External.Chord.PacketTest
