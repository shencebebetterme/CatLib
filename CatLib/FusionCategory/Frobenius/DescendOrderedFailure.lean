/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:13:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftOrderedFaces
public import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection

/-! # Descending an undetected class from arbitrary active marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}
open Boundary groupCohomology Module Chord
variable {A : Finset ℕ}

section
open AffineImage

variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]

/-- The original local exactness hypotheses all descend, including the
ones with nontrivial permutations of the contracted blocks. -/
theorem descend (irr : B.ρ.IsIrreducible) (b : cocycles₁ B)
    (h : ∀ t : OrderedFace n A, TrivialAlong b (t.cut r).subtype)
    (ne : H1π B b ≠ 0) (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card) :
    ∃ (τ : Representation ℂ (Ordered r A.card) B) (d : cocycles₁ (Rep.of τ)),
      τ.comp (Delete.active r ok) = B.ρ ∧ (∀ g, d (Delete.active r ok g) = b g) ∧
      τ.IsIrreducible ∧ H1π _ d ≠ 0 ∧
      ∀ f : Face A.card, TrivialAlong d (f.branch r).subtype := by
  have nt := Chord.nontrivial_of_failure B ok size b h ne
  obtain ⟨q,_,z⟩ := Delete.factor ok (by omega) (send b) (onto b)
    (AffineImage.central b irr nt ne)
  let τ : Representation ℂ (Ordered r A.card) B := (linear b).comp q
  let a := (motion b).comp q
  have act (g) (v : B) : a g v = τ g v + a g 0 := affine_formula b (q g) v
  let d : cocycles₁ (Rep.of τ) :=
    ⟨fun g => -a g 0,(mem_cocycles₁_iff _).mpr fun g l => by
      change -a (g*l) 0 = τ g (-a l 0) + -a g 0
      rw [map_mul,Equiv.Perm.mul_apply,act,map_neg,neg_add]⟩
  have t : τ.comp (Delete.active r ok) = B.ρ := congrArg ((linear b).comp) z
  have e (g) : d (Delete.active r ok g) = b g := by
    change -motion b (q.comp (Delete.active r ok) g) 0 = b g
    rw [z,send_apply,map_zero,zero_sub,neg_neg]
  refine ⟨τ,d,t,e,?_,?_,along _ ok (by omega) d ?_⟩
  · apply Companion.irreducible_of_pull (Delete.active r ok)
    change Representation.IsIrreducible (τ.comp (Delete.active r ok))
    rwa [t]
  · intro w
    obtain ⟨v,hv⟩ := (H1π_eq_zero_iff d).mp w
    apply ne
    refine (H1π_eq_zero_iff b).mpr ⟨v,funext fun g => ?_⟩
    change B.ρ g v - v = b g
    rw [← t,← e]
    exact congrFun hv (Delete.active r ok g)
  intro f
  obtain ⟨v,hv⟩ := h f
  refine ⟨v,fun x => ?_⟩
  change τ.comp (Delete.active r ok) x.val v - v = d (Delete.active r ok x.val)
  rw [t,e]
  exact hv x

variable (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)

include ok size in
theorem FullTest.active (h : FullTest A.card r) (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  intro b hb
  by_contra ne
  obtain ⟨τ,d,_,_,i,u,v⟩ := descend B irr b hb ne ok size
  exact u (h B τ i d v)

end

theorem ordered_of_full (h : ∀ m, 5 ≤ m → m ≤ n → FullTest m r) :
    OrderedBoundaryAt n r := by
  apply orderedBoundaryAt_iff_simple.mpr
  intro S ok size B _ irr _
  have k := Finset.card_le_card ok
  rw [Nat.card_Icc] at k
  exact (h S.card size (by omega)).active B ok size irr

theorem remaining_of_full (h : ∀ m, 6 ≤ m → m ≤ n → FullTest m r) :
    RemainingBoundary n r := by
  intro S ok size B _ irr _ _ _ _ _ _ _ _ _ _ _
  have k := Finset.card_le_card ok
  rw [Nat.card_Icc] at k
  exact (h S.card size (by omega)).active B ok (by omega) irr

end CatLib.Frobenius.Growth.Association.Blocks
