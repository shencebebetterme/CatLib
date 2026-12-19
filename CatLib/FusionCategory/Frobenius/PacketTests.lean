/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:44:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSpan
public import CatLib.FusionCategory.Frobenius.PacketConstituent

/-! # Packet restrictions before the geometric incidence test -/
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

variable [FiniteDimensional ℂ B]

/-- All tests involve the linear representation alone. The tests from
exchanging packets concern only the first three marks. -/
def Necessary : Prop :=
  ∀ (p q : S), CyclicGap p q →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (M : S → End ℂ W),
      let d := finrank ℂ (intertwining B p q M)
      (S.card - 3) * d ≤ finrank ℂ W ∧
      (∀ i : S, i ≠ p → i ≠ q →
        d ≤ finrank ℂ (LinearMap.range (M i - 1)) ∧
        (S.card - 4) * d + finrank ℂ (LinearMap.range (M i - 1)) ≤ finrank ℂ W) ∧
      (∀ c : S, c ≠ p → c ≠ q → ∀ A : Finset S, p ∉ A → q ∉ A → c ∉ A →
        A.card * d ≤ finrank ℂ (fixedOutside M A c)) ∧
      (∀ c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
        d ≤ finrank ℂ (intersection p q M) ∧
        (S.card - 3) * d ≤ finrank ℂ (total p q M) ∧
        finrank ℂ (total p q M) ≤ d + (S.card - 2) * (finrank ℂ W - (S.card - 3) * d) ∧
        (0 < d → (S.card - 3) * d < finrank ℂ W))

variable {B} {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include w in
theorem necessary : Necessary B := by
  intro i j gap W _ _ _ M
  refine ⟨bound w gap M,fun _ ip iq => motion_bounds w gap M ip iq,
    fun _ cp cq A hp hq hc => localized w gap cp cq A hp hq hc M,?_⟩
  intro k ij jk start
  exact ⟨common_bound w ij jk start M,total_lower w ij M,total_upper w ij jk start M,
    strict w ij jk start M⟩

include w pq qc first in
theorem first_bound (U : Subrepresentation (part B N)) (ne : U ≠ ⊥) :
    S.card - 2 ≤ finrank ℂ U.toSubmodule := by
  have pos := multiplicity_pos w (.inl pq) U ne
  have h := strict w pq qc first (matrices B p q U) pos
  have k := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pos) h
  omega

include w pq in
theorem sum_top (U : Subrepresentation (part B N)) :
    total p q (matrices B p q U) = ⊤ := by
  let : (N).Normal := packet_normal_next w.ok (.inl pq) w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  obtain ⟨f,hf,eq⟩ := Constituent.split ss U
  let M := matrices B p q U
  have mem : f ∈ intertwining B p q M := fun i v => eq ⟨_,motion_mem i⟩ v
  apply top_unique
  intro u _
  exact range_le w pq M _ (fun _ ip iq => image_le M ip iq) ⟨f,mem⟩ ⟨u,hf u⟩

include w pq qc first in
theorem constituent_bound (U : Subrepresentation (part B N)) :
    let d := finrank ℂ (intertwining B p q (matrices B p q U))
    let u := finrank ℂ U.toSubmodule
    u ≤ d + (S.card - 2) * (u - (S.card - 3) * d) := by
  have top := sum_top w pq U
  have h := total_upper w pq qc first (matrices B p q U)
  dsimp only at h
  rw [top,finrank_top] at h
  exact h

theorem detect (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (h : ¬ Necessary B) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  exact h (necessary (show WindowWitness B a v from ⟨hr,ok,size,irr,loc,fail,hv⟩))

include pq qc first in
theorem detect_first (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible)
    (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    (small : finrank ℂ U.toSubmodule ≤ S.card - 3) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have bad : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  have := first_bound bad pq qc first U ne
  omega

end CatLib.Frobenius.External.Chord.PacketTest
