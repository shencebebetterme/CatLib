/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:14:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DescendOrderedFailure

/-! # Exact reduction of the higher boundary question to full active sets -/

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

theorem full_of_joint
    (h : ∀ B : Rep.{0} ℂ (orderedMoving (n := n) r 1 (Finset.Icc 1 n)),
      ∀ [FiniteDimensional ℂ B], B.ρ.IsIrreducible →
        JointOn (fun f : Face n => (f.cut r).subtype) B) : FullTest n r := by
  intro V _ _ _ τ irr b hb
  let G := orderedMoving (n := n) r 1 (Finset.Icc 1 n)
  have onto : Surjective G.subtype := by
    intro g
    exact ⟨⟨g,by rw [show G = ⊤ from orderedMoving_top n r]; trivial⟩,rfl⟩
  let B := Boundary.pull (Rep.of τ) G.subtype
  have i : B.ρ.IsIrreducible :=
    same_image_irreducible irr (onto.range_comp τ)
  let : FiniteDimensional ℂ B := inferInstanceAs (FiniteDimensional ℂ V)
  have zero : H1π B (restrict b G.subtype) = 0 := by
    apply h B i
    intro f
    obtain ⟨v,hv⟩ := hb f
    exact ⟨v,fun x => hv ⟨x.val.val,x.property⟩⟩
  obtain ⟨v,hv⟩ := (trivialAlong_iff b G.subtype).mpr zero
  apply (H1π_eq_zero_iff b).mpr
  refine ⟨v,funext fun g => ?_⟩
  obtain ⟨x,rfl⟩ := onto g
  exact hv x

theorem full_of_ordered (size : 5 ≤ n) (h : OrderedBoundaryAt n r) : FullTest n r := by
  apply full_of_joint
  intro B _ irr
  have e : 5 ≤ (Finset.Icc 1 n).card := by rw [Nat.card_Icc]; omega
  exact h.faces (Finset.Subset.refl _) e _ B rfl inferInstance

theorem full_of_remaining (hr : 3 ≤ r) (size : 6 ≤ n) (h : RemainingBoundary n r) :
    FullTest n r := by
  apply full_of_joint
  intro B _ irr b hb
  let S := Finset.Icc 1 n
  have ok : S ⊆ Finset.Icc 1 n := Finset.Subset.refl _
  have lt : 6 ≤ S.card := by rw [show S = Finset.Icc 1 n from rfl,Nat.card_Icc]; omega
  have c : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  by_contra bad
  choose x hx using Chord.omitted B b ok (by omega) hb
  have w : WindowWitness B b x := ⟨by omega,ok,by omega,irr,hb,bad,hx⟩
  have ranks := w.parity_bands lt
  exact bad (h S ok lt B irr (w.parity_bands lt) (w.quadratic_rank lt)
    (fun _ _ _ => w.short_rank lt) (fun _ _ _ => w.short_fixed lt)
    w.short_products (fun _ _ _ => w.outer_rank lt) w.moves_neighbors
    (Chord.fixed_bound B (by omega) ok lt irr b hb bad)
    (w.diagonal_rank lt (by omega)) (w.sparse_fans lt) w.large_neighbors b hb)

theorem ordered_iff :
    (∀ n, OrderedBoundaryAt n r) ↔ (∀ n, 5 ≤ n → FullTest n r) :=
  ⟨fun h n e => full_of_ordered e (h n),fun h _ => ordered_of_full fun m t _ => h m t⟩

theorem remaining_iff (hr : 3 ≤ r) :
    (∀ n, 6 ≤ n → RemainingBoundary n r) ↔ (∀ n, 6 ≤ n → FullTest n r) :=
  ⟨fun h n e => full_of_remaining hr e (h n e),
    fun h _ _ => remaining_of_full fun m t _ => h m t⟩

end CatLib.Frobenius.Growth.Association.Blocks
