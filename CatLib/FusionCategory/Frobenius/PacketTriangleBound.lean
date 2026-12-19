/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:41:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTriangles
public import CatLib.FusionCategory.Frobenius.OmissionSplit

/-! # Tests on the fixed spaces of every consecutive packet -/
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

def TriangleTests : Prop :=
  ∀ p q : S, Gap p q → ∀ U : Subrepresentation (part B (packet (n := n) r p q)), IsAtom U →
    ∀ a ∈ active p q, ∀ d ∈ active p q, a ≠ d → ∀ k : ℕ,
      let M := matrices B p q U
      finrank ℂ (intertwining B p q M) + finrank ℂ (shifts M p q a d) ≤
        finrank ℂ (bridges M p q k a d)

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    {a d : S} (ha : a ∈ active p q) (hd : d ∈ active p q) (ad : a ≠ d)
    (U : Subrepresentation (part B (packet (n := n) r p q))) (atom : IsAtom U)

include ok size hr irr pq ha hd ad

theorem triangle_bound [FiniteDimensional ℂ W] {M : S → End ℂ W}
    (lift : CanLift B p q M) (k : ℕ) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (shifts M p q a d) ≤ finrank ℂ (bridges M p q k a d) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  obtain ⟨F,hF⟩ := bridge_embedding ok size hr irr pq s (finBasis ℂ (invisible B)) lift ha hd ad k
  have bound := LinearMap.finrank_le_finrank_of_injective hF
  simpa only [finrank_prod,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using bound

omit ok size hr irr pq ha hd ad in
theorem triangle_tests {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x) :
    TriangleTests B := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro i j ij V simple l hl t ht lt k M
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (triangle_bound w.ok w.size w.level w.irr ij hl ht lt (canLift_of_onto (onto_simple V simple)) k)

include atom in
theorem detect_triangle (k : ℕ)
    (small : bridges (matrices B p q U) p q k a d ≤ shifts (matrices B p q U) p q a d) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose v hv using omitted B b ok size loc
  have w : WindowWitness B b v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  have pos := multiplicity_pos w (.inl pq) U atom.1
  have bound := triangle_tests w p q pq U atom a ha d hd ad k
  dsimp only at bound
  have le := Submodule.finrank_mono small
  omega

end CatLib.Frobenius.External.Chord.PacketTest
