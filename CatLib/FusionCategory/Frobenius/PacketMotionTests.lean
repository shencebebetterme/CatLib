/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:06:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRowMass

/-! # Simultaneous quadratic constraints for boundary detection -/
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

variable [FiniteDimensional ℂ B]

/-- Each row tests the images of the differences from one active motion.
For the first pair the identity also serves as a reference. -/
structure MotionTests (p q : S) : Prop where
  escape : ∀ i ∈ active p q, let Y := LinearMap.range (B.ρ (packetStep n r p q i) - 1)
    trapped (active p q) (fun j => B.ρ (packetStep n r p q j)) Y (finrank ℂ Y) = ⊥
  covers : ∀ U : Subrepresentation (part B (packet (n := n) r p q)),
    let M := matrices B p q U
    ∀ R V : Finset S, R ∪ V = active p q → R ⊂ active p q → V ⊂ active p q →
      finrank ℂ (intertwining B p q M) + finrank ℂ ↥(rowFixed M R ⊔ rowFixed M V) ≤
        finrank ℂ (rowFixed M (R ∩ V))
  centeredRanks : ∀ U : Subrepresentation (part B (packet (n := n) r p q)),
    let M := matrices B p q U
    ∀ i ∈ active p q, let d := finrank ℂ (intersection p q (centered M i))
    finrank ℂ (intertwining B p q M) + finrank ℂ (errorShift M p q i) ≤ d ∧
      ∀ a : S → ℂ, d ≤ quadraticCost p q (centered M i) a
  firstRanks : ∀ c : S, Gap q c → (∀ i : S, p ≤ i) →
    ∀ U : Subrepresentation (part B (packet (n := n) r p q)),
    let M := matrices B p q U
    let d := finrank ℂ (intersection p q M)
    finrank ℂ (intertwining B p q M) + finrank ℂ (testValues M (active p q)) ≤ d ∧
      ∀ a : S → ℂ, d ≤ quadraticCost p q M a

variable {B} {b : cocycles₁ B} {x : S → B}

theorem motion_tests (w : WindowWitness B b x) (pq : Gap p q) :
    MotionTests B p q := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  constructor
  · exact fun _ hi => escape_image w pq hi
  · intro U M R V cover left right
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
      (packet_cover_rank w.ok w.size w.level w.irr pq U cover left right)
  · intro U M i hi d
    exact ⟨(Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
      (centered_multiplicity w.ok w.size w.level w.irr pq hi U),centered_bound w pq hi U⟩
  intro c qc first U M d
  exact ⟨(Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (first_multiplicity w.ok w.size w.level w.irr pq qc first U),quadratic_bound w pq U⟩

theorem packet_mass {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (w : WindowWitness B b x) (pq : Gap p q) (M : S → End ℂ W)
    (lift : CanLift B p q M) :
    (S.card - 3) * (finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M)) +
      ∑ j ∈ active p q, finrank ℂ (errorShift M p q j) ≤ finrank ℂ W := by
  have h := (mass_of_rows M w.ok w.size w.level w.irr pq lift (active p q)
    (Finset.Subset.refl _)).trans (Submodule.finrank_le _)
  rwa [active_card pq.lt.ne,Nat.sub_sub] at h

theorem detect_mass (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (U : Subrepresentation (part B N))
    (small : let M := matrices B p q U
      finrank ℂ U.toSubmodule < (S.card - 3) * finrank ℂ (intertwining B p q M) +
        ∑ j ∈ active p q, finrank ℂ (errorShift M p q j)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  exact small.not_ge ((Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ pos)) _).trans (packet_mass w pq _ (lift_inside ok hr irr pq U)))

theorem detect_cover (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    {R V : Finset S} (cover : R ∪ V = active p q)
    (left : R ⊂ active p q) (right : V ⊂ active p q)
    (le : rowFixed (matrices B p q U) (R ∩ V) ≤
      rowFixed (matrices B p q U) R ⊔ rowFixed (matrices B p q U) V) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  have h := ((motion_tests w pq).covers U R V cover left right).trans (Submodule.finrank_mono le)
  have pos := multiplicity_pos w (.inl pq) U ne
  omega

theorem detect_centered (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    {i : S} (hi : i ∈ active p q) (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    (a : S → ℂ) (quad : ∀ j ∈ active p q,
      quadraticPart (centered (matrices B p q U) i j) (a j) = 0) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  obtain ⟨lo,up⟩ := (motion_tests w pq).centeredRanks U i hi
  have pos := multiplicity_pos w (.inl pq) U ne
  have cost := lo.trans (up a)
  have zero : quadraticCost p q (centered (matrices B p q U) i) a = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [quad j j.property,LinearMap.range_zero,finrank_bot]
  rw [zero] at cost
  omega

theorem certificates_of_motion_failure (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (h : ¬ ∀ p q : S, Gap p q → MotionTests B p q) (i : S) : MatrixCertificate B i := by
  apply (matrix_certificate_iff B ok size hr i).mpr
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  exact h fun _ _ => motion_tests w


end CatLib.Frobenius.External.Chord.PacketTest
