/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:05:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketLoss
public import CatLib.FusionCategory.Frobenius.PacketSurjection

/-! # Testing boundary detection on each simple constituent of one packet -/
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

open Defect

theorem active_card (ne : p ≠ q) : (active p q).card = S.card - 2 := by
  unfold active
  rw [Finset.card_erase_of_mem (by simp [ne.symm]),Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_coe]
  omega

def EnoughQuotients : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
    ∀ U : Subrepresentation (part B (packet (n := n) r p q)), IsAtom U →
      let M := matrices B p q U
      let d := finrank ℂ (intertwining B p q M)
      let m := S.card - 2
      0 < d ∧ d ≤ loss M p q ∧
        (m*(m-1)-1) * loss M p q + (m-1) * finrank ℂ (testValues M (active p q)) ≤
          (m-1) * finrank ℂ U.toSubmodule

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)
include ok size hr irr pq qc first

theorem weighted (U : Subrepresentation (part B N)) (atom : IsAtom U) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q (matrices B p q U)) ≤
      loss (matrices B p q U) p q := by
  have h := projected_bound ok size hr irr pq qc first (onto_simple U atom)
  unfold loss
  omega

/-- The space of missed classes, counted with multiplicity, is bounded
separately for every simple packet constituent, including those of
infinite-image representations. -/
theorem weighted_dimension (U : Subrepresentation (part B N)) (atom : IsAtom U) :
    let M := matrices B p q U
    let m := S.card - 2
    let d := finrank ℂ (intertwining B p q M)
    (m*(m-1)-1) * (finrank ℂ (invisible B) * d) +
        (m-1) * finrank ℂ (testValues M (active p q)) ≤ (m-1) * finrank ℂ U.toSubmodule := by
  intro M m d
  by_cases ne : invisible B = ⊥
  · rw [ne,finrank_bot,zero_mul,mul_zero,zero_add]
    exact Nat.mul_le_mul_left _ (Submodule.finrank_le _)
  obtain ⟨a,ha,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s⟩ := hasSection B
  obtain ⟨v,w⟩ := witness s ok size hr irr (u := ⟨a,ha⟩) (fun h => nz (congrArg Subtype.val h))
  have card : (active p q).card = m := active_card pq.lt.ne
  have bound := loss_bound M (show 3 ≤ (active p q).card by rw [card]; unfold m; omega)
    (sum_top w pq U)
  dsimp only at bound
  rw [card] at bound
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (weighted ok size hr irr pq qc first U atom)) _).trans bound

omit ok size hr irr pq qc first in
theorem enough_quotients {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x) :
    EnoughQuotients B := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have ne : invisible B ≠ ⊥ := by
    intro e
    have h := (invisible_iff B b).mpr w.localize
    rw [e,Submodule.mem_bot] at h
    exact w.fail h
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr ne
  intro i j k ij jk start U atom M d m
  refine ⟨multiplicity_pos w (.inl ij) U atom.1,(Nat.le_mul_of_pos_left d pos).trans
    (weighted w.ok w.size w.level w.irr ij jk start U atom),?_⟩
  have card : (active i j).card = m := active_card ij.lt.ne
  have h := loss_bound M (show 3 ≤ (active i j).card by
    rw [card]; unfold m; have := w.size; omega) (sum_top w ij U)
  dsimp only at h
  rw [card] at h
  exact h

theorem detect_constituent (U : Subrepresentation (part B N)) (atom : IsAtom U)
    (small : loss (matrices B p q U) p q < finrank ℂ (intertwining B p q (matrices B p q U))) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have w : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  exact small.not_ge ((enough_quotients w p q c pq qc first U atom).2.1)

end CatLib.Frobenius.External.Chord.PacketTest
