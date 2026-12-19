/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:23:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFrame

/-! # Separating vectors for the packet commutant -/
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
variable {W : Type} [AddCommGroup W] [Module ℂ W]



open Defect

/-- One vector works simultaneously for every coefficient map. The global
solution and the coefficient map may both depend on this vector. -/
def Separates (p q : S) (u : B) : Prop :=
  ∀ f : commutant B p q, f.val u ∈ allValues B p q → f = 0

def HasFrames : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
    ∃ u ∈ frames B p q, Separates B p q u

variable {B} {b : cocycles₁ B} {x : S → B} {c : S}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x)
    (pq : Gap p q) {M : S → End ℂ W}
include w pq in
/-- A single displacement from an exchanged chart survives every nonzero
intertwiner into a target admitting equivariant lifting. -/
theorem separate_projection (lift : CanLift B p q M) {u y : B}
    (eq : ∀ i ∈ active p q, B.ρ (D i) y - y = u + b (D i))
    (f : intertwining B p q M) (mem : f.val u ∈ testValues M (active p q)) : f = 0 := by
  by_contra ne
  obtain ⟨v,hv⟩ := mem
  let F := fun _ : Unit => f
  have one (z : Unit → B) : aggregate F z = f.val (z ()) := by
    change ∑ i : Unit, f.val (z i) = _
    simp
  obtain ⟨z,hz⟩ := lift F (fun e => ne (congrFun e ())) v fun j hj =>
    ⟨fun _ => u,(one _).trans (hv j hj).symm⟩
  apply ne
  apply cyclic_of_steps w (.inl pq) (y-z ()) f
  intro i
  by_cases off : i = p ∨ i = q
  · rw [inactive w pq i off,sub_self,map_zero]
  have hi : i ∈ active p q := by simp [active,(not_or.mp off).1,(not_or.mp off).2]
  have h := hz i hi
  rw [one,hv i hi,← f.property i,← map_sub] at h
  change f.val (B.ρ (D i) (y-z ()) - b (D i) - (y-z ())) = 0
  rw [sub_right_comm,map_sub (B.ρ (D i)),sub_sub_sub_comm,eq i hi,
    sub_right_comm,add_sub_cancel_right,map_sub,h,sub_self]

include w in
theorem has_frames : HasFrames B := by
  intro i j k ij jk start
  obtain ⟨u,mem,y,eq⟩ := with_frame w ij jk start
  let P := packet (n := n) r i j
  let : P.Normal := packet_normal w.ok ij w.level
  have irr := w.irr
  have ss : (part B P).IsSemisimpleRepresentation := normal_restriction B.ρ P inferInstance
  exact ⟨u,mem,separate_projection w ij (canLift_of_semisimple (part B P) ss) eq⟩

/-- A test allowing the obstructing endomorphism to vary with the vector. -/
def Collapses (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (p q : S) : Prop :=
  ∀ u ∈ frames B p q, ∃ f : commutant B p q, f ≠ 0 ∧ f.val u ∈ allValues B p q

omit [FiniteDimensional ℂ B] in
theorem Separates.excludes {u : B} (h : Separates B p q u) (mem : u ∈ frames B p q) :
    ¬ Collapses B p q := by
  intro collapse
  obtain ⟨f,ne,global⟩ := collapse u mem
  exact ne (h f global)

end CatLib.Frobenius.External.Chord.PacketTest
