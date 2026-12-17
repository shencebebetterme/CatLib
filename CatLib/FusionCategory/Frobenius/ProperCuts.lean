/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:18:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleSplitting
public import CatLib.FusionCategory.Frobenius.NormalRestriction

/-! # Proper cuts use only smaller braid actions

An interval subgroup for a nonempty set of cuts acts by categorical
turns on one fewer packet than there are cuts. This gives the strict
decrease needed when the original word already contains a stationary
strand for the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open Sphere Cuts Boundary Representation
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {n : ℕ} (F : I → C) (t : BraidingTwist C) (r : ℕ) (w : Fin n → I)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    (ss : ∀ m, m+1 < n → ∀ X S : C, (multiplicities X S m).IsSemisimpleRepresentation)

include ht act ss in
theorem proper_at_end (a : GroupOn n) (S : Finset ℕ) (last : n ∈ S)
    (le : ∀ i ∈ S, i ≤ n) (lt : S.card < n) :
    IsSemisimpleRepresentation (σ.dual.comp (moving r w a S).subtype) := by
  obtain ⟨k,e,l,rfl,hcard,eq⟩ := partition_card F (w ∘ endpointPerm n a) S last le
  have hlen : (packed (F := F) l e).size = n := congrArg Sigma.fst eq
  subst n
  have he : w ∘ endpointPerm _ a = (packed (F := F) l e).colors :=
    (eq_of_heq (Sigma.mk.inj eq).2).symm
  apply packed_semisimple t r ht l e a he σ act
  apply of_constant
  intro X
  apply of_plain
  apply plain_split_at
  intro Z
  exact normal_restriction _ _ (dual_semisimple (ss l.length (hcard.trans_lt lt) X Z))

include ht act ss in
theorem proper_cuts (hn : 1 < n) (a : GroupOn n) (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n)
    (lt : S.card < n) :
    IsSemisimpleRepresentation (σ.dual.comp (moving r w a S).subtype) := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · have hm : moving r w a ∅ = moving r w a {n} := by
      apply le_antisymm <;> rw [moving_le] <;> simp
    rw [hm]
    exact proper_at_end F t r w σ ht act ss a {n} (by simp) (by simp) (by simpa)
  obtain ⟨a',T,last,sub,card,eq⟩ := last_cut_card r w a S ok ne
  rw [eq]
  exact proper_at_end F t r w σ ht act ss a' T last
    (fun i hi => (Finset.mem_Icc.mp (sub hi)).2) (card.trans_lt lt)

end CatLib.Frobenius.Disk.Slots
