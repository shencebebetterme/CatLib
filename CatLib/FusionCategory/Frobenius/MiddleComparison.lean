/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:15:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndMiddleBar
public import CatLib.FusionCategory.Frobenius.ComparisonProduct

/-! # Computing the local comparison with a fixed auxiliary complex

The bar with trivial inner slots supplies the entire insertion datum
once its positive degrees are locally exact and multiplication on
degree-zero homology splits up to a denominator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "P" => Bimod.regular (Mon.mk (total X))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive
local notation "G" => Bar.ordinaryMiddle (total X)

/-- Degree-zero homology of the two-sided bar over invariants. -/
abbrev balanced := cokernel ((G).d 1 0)

def balancedMul : balanced X ⟶ P :=
  Bar.productMap B G (Bar.ordinaryInclusion B)

def SplitAt (S : Submonoid R) : Prop :=
  ∃ (s : S) (v : P ⟶ balanced X), v ≫ balancedMul X = leftScalar X P s.val

def MiddleExactAt (S : Submonoid R) : Prop :=
  ∀ i, ExactAtPoints X S ((G).d (i+2) (i+1)) ((G).d (i+1) i)

theorem localInsertion_of_middle (S : Submonoid R)
    (hs : MiddleExactAt X S) (split : SplitAt X S) :
    LocalInsertion X p S :=
  localInsertion_of_product X p S G (Bar.ordinaryInclusion B)
    (Bar.inserts_ordinary B (indRotation p)) hs split

open ColoredBraid
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

theorem localLifting_of_middle
    (h : ∀ (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      MiddleExactAt Q m.primeCompl ∧ SplitAt Q m.primeCompl) :
    Dilation.LocalLifting F p := by
  apply localLifting_of_insertion p F
  intro m hm ha
  exact localInsertion_of_middle Q p m.primeCompl (h m ha).1 (h m ha).2

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
