/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:35:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketBounds

/-! # Small subrepresentations of a single packet detect boundary classes -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]



def matrices (p q : S) (U : Subrepresentation (part B (packet (n := n) r p q))) :
    S → End ℂ U.toSubmodule := fun i => U.toRepresentation ⟨_,motion_mem i⟩

variable {B} {b : cocycles₁ B} {x : S → B}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x) (gap : CyclicGap p q)

include w gap

theorem multiplicity_pos (U : Subrepresentation (part B N)) (ne : U ≠ ⊥) :
    0 < finrank ℂ (intertwining B p q (matrices B p q U)) := by
  let : (N).Normal := packet_normal_next w.ok gap w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  obtain ⟨f,hf,eq⟩ := Constituent.split ss U
  apply Submodule.one_le_finrank_iff.mpr
  intro e
  have mem : f ∈ intertwining B p q (matrices B p q U) :=
    fun i v => eq ⟨_,motion_mem i⟩ v
  rw [e,Submodule.mem_bot] at mem
  apply ne
  apply bot_unique
  intro v hv
  have t := hf ⟨v,hv⟩
  rw [mem] at t
  exact (congrArg Subtype.val t.symm : v = 0)

theorem subspace_bound (U : Subrepresentation (part B N)) (ne : U ≠ ⊥) :
    S.card - 3 ≤ finrank ℂ U.toSubmodule :=
  (Nat.le_mul_of_pos_right _ (multiplicity_pos w gap U ne)).trans
    (bound w gap (matrices B p q U))

/-- At the smallest possible dimension every active motion differs
from the identity in rank one and the constituent occurs once. -/
theorem minimal (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    (eq : finrank ℂ U.toSubmodule = S.card - 3) :
    finrank ℂ (intertwining B p q (matrices B p q U)) = 1 ∧
    ∀ i : S, i ≠ p → i ≠ q →
      finrank ℂ (LinearMap.range (matrices B p q U i - 1)) = 1 := by
  have sz := w.size
  have pos := multiplicity_pos w gap U ne
  have bnd := bound w gap (matrices B p q U)
  rw [eq] at bnd
  have one : finrank ℂ (intertwining B p q (matrices B p q U)) = 1 := by
    have h : 0 < S.card - 3 := by omega
    have upper : (S.card - 3) * finrank ℂ (intertwining B p q (matrices B p q U)) ≤ (S.card - 3) * 1 := by
      rw [mul_one]; exact bnd
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left upper h) pos
  refine ⟨one,fun i ip iq => ?_⟩
  have e := motion_bounds w gap (matrices B p q U) ip iq
  have min := e.1
  have max := e.2
  rw [one,eq,mul_one] at max
  rw [one] at min
  exact Nat.le_antisymm (by omega) min

omit w gap in
theorem detect_small (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (g : CyclicGap p q)
    (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    (small : finrank ℂ U.toSubmodule < S.card - 3) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra h
  choose v hv using omitted B a ok size loc
  have fail : WindowWitness B a v := ⟨hr,ok,size,irr,loc,h,hv⟩
  exact small.not_ge (subspace_bound fail g U ne)

end CatLib.Frobenius.External.Chord.PacketTest
