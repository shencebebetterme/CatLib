/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:17:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutPosition
public import CatLib.FusionCategory.Frobenius.CutSemisimple
public import CatLib.FusionCategory.Frobenius.ListSemisimple

/-! # The cut restrictions from categorical turns of arbitrary objects -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}


open Sphere Cuts Boundary Representation
namespace Slots

variable (F) (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)

/-- No cut sets, braid actions or homomorphisms occur in this condition. -/
def TurnSplitting : Prop :=
  ∀ (l : List (Packet I)) (Y : C), SplitFamily (family (label F) t l Y)

variable (r : ℕ) (w : Fin n → I)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)

include ht act in
theorem at_end (a : GroupOn n) (S : Finset ℕ) (last : n ∈ S) (le : ∀ i ∈ S, i ≤ n)
    (h : TurnSplitting F t) :
    IsSemisimpleRepresentation (σ.dual.comp (moving r w a S).subtype) := by
  obtain ⟨k,e,l,rfl,eq⟩ := partition F (w ∘ endpointPerm n a) S last le
  have hlen : (packed (F := F) l e).size = n := congrArg Sigma.fst eq
  subst n
  have he : w ∘ endpointPerm _ a = (packed (F := F) l e).colors :=
    (eq_of_heq (Sigma.mk.inj eq).2).symm
  exact packed_semisimple t r ht l e a he σ act (h l _)

include ht act in
theorem all_cuts (h : TurnSplitting F t) : Cuts.Semisimple (Rep.of σ.dual) := by
  intro a S ok
  change IsSemisimpleRepresentation (σ.dual.comp (moving r w a S).subtype)
  rcases S.eq_empty_or_nonempty with rfl|ne
  · have hm : moving r w a ∅ = moving r w a {n} := by
      apply le_antisymm <;> rw [moving_le] <;> simp
    rw [hm]
    exact at_end F t ht r w σ act a {n} (by simp) (by simp) h
  obtain ⟨a',T,last,sub,eq⟩ := last_cut r w a S ok ne
  rw [eq]
  exact at_end F t ht r w σ act a' T last (fun i hi => (Finset.mem_Icc.mp (sub hi)).2) h

end Slots
end CatLib.Frobenius.Disk
