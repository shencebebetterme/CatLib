/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:54:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordAttachment

/-! # Word tests for compatibility of the four-point cocycle periods -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere
variable {J' : Type*} [Fintype J'] (τ : I ≃ J') {n r : ℕ} {w : Fin n → J'}
    (t : BraidingTwist C) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)

local notation "c" => content w ∘ τ
local notation "A" => Rep.of σ.dual
local notation "f" => standard τ r (w := w)


variable (L : ∀ a b d e h, Entry F t (content w ∘ τ) σ (standard τ r a b d e h) a b d e)
    (hr : 0 < r)

def wordSamples (N : Normalizations τ σ) (b' : cocycles₁ A) : Spelling.Values F :=
  fun a b d e u v j x z =>
    if h : Active c a b d e then
      (N a b d e h).period (restrict b' (f a b d e h)) ((L a b d e h).toFiber u v j x z)
    else 0

theorem raw_samples (N : Normalizations τ σ) (b' : cocycles₁ A) :
    Spelling.raw F (samples F τ t σ L hr N b') = wordSamples F τ t σ L N b' := by
  funext a b d e u v j x z
  unfold Spelling.raw Spelling.pullback samples wordSamples
  split
  · apply Entry.evaluate
  · rfl

/-- Both relations on tensor words, using only the normalized periods on
the original representation and the changes of disk coordinates. -/
def WordRelations : Prop :=
  ∀ b' : cocycles₁ A, ∃ N : Normalizations τ σ,
    Spelling.CyclicOnWords F c (wordSamples F τ t σ L N b') ∧
    Spelling.PentagonOnWords F c (wordSamples F τ t σ L N b')

theorem word_relations_iff (ht : t.θ.hom.app (⨁ F) = 𝟙 _) :
    WordRelations F τ t σ L ↔ Relations F τ t σ L hr t.toPivotal := by
  unfold Relations WordRelations
  simp_rw [Spelling.cyclic_iff F t ht,Spelling.pentagon_iff F t ht,raw_samples]

end CatLib.Frobenius.Disk
