/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:12:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Simultaneous
public import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection
public import CatLib.FusionCategory.Frobenius.OrderedTests

/-! # Common sections and boundary detection from fixed-system finiteness
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

open Axes Module groupCohomology Growth Growth.Association Growth.Association.Move Growth.Torus
open Sphere Hodge Hodge.Weighted External External.Companion External.Companion.Weights
variable {r n : ℕ} {G V W D : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {A : Representation ℂ (Ordered r n) V}
    {B : Representation ℂ (Ordered r n) W}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {Q : Packets n}
variable {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}
    {J : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

structure FiveCase (r : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  τ : Representation ℂ (Ordered r 5) V
  semi : τ.IsSemisimpleRepresentation

attribute [instance] FiveCase.add FiveCase.mod FiveCase.finite

def FiveWeights (r : ℕ) (μ : Hodge.Weighted.Weights (Ordered r 4)) :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∃ s : Hodge.Weighted.System μ V, FiveCompatible s.forms

theorem ArithmeticOrdered.five (a : ArithmeticOrdered r 5) (hr : 0 < r) :
    ∃ μ, FiveWeights r μ := by
  obtain ⟨ν,t⟩ := a.family_five hr (fun d : FiveCase r => d.τ) (fun d => d.semi)
  refine ⟨ν,?_⟩
  intro V _ _ _
  have q (A : Representation ℂ (Ordered r 5) V) (s : A.IsSemisimpleRepresentation) :
      Chambers ν A := t { V := V, τ := A, semi := s }
  have k := q (Representation.trivial ℂ (Ordered r 5) V)
    (RepresentationTheory.semisimple_of_finite_image _
      ((finite_singleton (1 : End ℂ V)).subset (range_subset_iff.mpr fun _ => rfl)))
  exact ⟨k.system,fun A s => (q A s).solve Five.chart⟩

theorem FiveWeights.chamber (h : FiveWeights r μ) : FiveChamber r := by
  intro U _ _ _
  obtain ⟨s,e⟩ := h U
  exact ⟨_,e⟩

theorem ArithmeticOrdered.pentagon (a : ArithmeticOrdered r 5) (hr : 0 < r) :
    PentagonTests r := by
  obtain ⟨_,h⟩ := a.five hr
  exact (pentagonTests_iff hr).mpr h.chamber

def AllLengths (r : ℕ) := ∀ n, 5 ≤ n → ArithmeticOrdered r n

theorem packet_size (Q : Packets n) : 5 ≤ n := by
  have p := Q.positive
  have a := Q.ordered (show 0 < 1 by decide)
  have b := Q.ordered (show 1 < 2 by decide)
  have c := Q.ordered (show 2 < 3 by decide)
  have d := Q.ordered (show 3 < 4 by decide)
  have e := Q.bound
  omega

theorem AllLengths.sections (h : AllLengths r) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A : Representation ℂ (Ordered r n) V), A.IsSemisimpleRepresentation → Chambers μ A := by
  obtain ⟨ν,t⟩ := (h 5 le_rfl).five hr
  refine ⟨ν,?_⟩
  intro n V _ _ _ A s
  obtain ⟨w,c⟩ := t V
  refine ⟨w,fun Q => ?_⟩
  obtain ⟨_,y⟩ := (h n (packet_size Q)).single hr s Q
  exact Q.compatible_of_five w.forms A hr t.chamber c y.conditions.1

theorem AllLengths.forms (h : AllLengths r) (hr : 0 < r) : OrderedFormsAt r := by
  obtain ⟨_,w⟩ := h.sections hr
  intro V _ _ _
  have k := w 5 V (Representation.trivial ℂ (Ordered r 5) V)
    (RepresentationTheory.semisimple_of_finite_image _
      ((finite_singleton (1 : End ℂ V)).subset (range_subset_iff.mpr fun _ => rfl)))
  exact ⟨k.system.forms,fun {_} _ A s => (w _ V A s).solve⟩

open Boundary Disk.Cuts

theorem ArithmeticOrdered.joint {S : Finset ℕ} (h : ArithmeticOrdered r S.card) (hr : 0 < r)
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_fans ok size B irr
  intro T e
  have := same_image_irreducible irr e
  exact h.fans hr (A := T) inferInstance

theorem AllLengths.boundary (h : AllLengths r) (hr : 0 < r) (n : ℕ) : OrderedBoundaryAt n r := by
  apply orderedBoundaryAt_iff_simple.mpr
  intro S ok size B _ irr _
  exact (h _ size).joint hr ok size B irr

theorem remaining_boundary (h : ∀ m, 6 ≤ m → m ≤ n → ArithmeticOrdered r m) (hr : 0 < r) :
    RemainingBoundary n r := by
  intro S ok size B _ irr _ _ _ _ _ _ _ _ _ _ _
  have k := Finset.card_le_card ok
  rw [Nat.card_Icc] at k
  exact (h _ size (by omega)).joint hr ok (by omega) B irr

end CatLib.Frobenius.Deformation
