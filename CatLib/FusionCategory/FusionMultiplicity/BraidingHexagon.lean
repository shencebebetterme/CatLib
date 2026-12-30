/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:30:27 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingExpansion
public import CatLib.FusionCategory.FusionMultiplicity.PathCoefficients

/-! # The two hexagons in matrix coordinates

Restriction to homogeneous lines extracts the scalar equations. In the
other direction the equations on occupied paths recover the full
hexagons on arbitrary graded vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
set_option maxHeartbeats 700000

namespace CrossingMatrix
variable (A : N.Recoupling k) (R S : N.CrossingMatrix k)
local notation "L" => GradedVec.line k

/-- Move the left input past a pair. -/
def ForwardHexagon : Prop :=
  ∀ X Y Z, assocHom A X Y Z ≫ map R X (N.tensor Y Z) ≫ assocHom A Y Z X =
    N.tensorHom (map R X Y) (𝟙 Z) ≫ assocHom A Y X Z ≫ N.tensorHom (𝟙 Y) (map R X Z)

/-- Move the right input past a pair. -/
def ReverseHexagon : Prop :=
  ∀ X Y Z, assocInv A X Y Z ≫ map R (N.tensor X Y) Z ≫ assocInv A Z X Y =
    N.tensorHom (𝟙 X) (map R Y Z) ≫ assocInv A X Z Y ≫ N.tensorHom (map R X Z) (𝟙 Y)

/-- Turn invertible crossings satisfying both categorical hexagons into R-symbols. -/
def symbols (rows : ∀ a b c, R a b c * S b a c = 1) (cols : ∀ a b c, S a b c * R b a c = 1)
    (fwd : ForwardHexagon A R) (rev : ReverseHexagon A R) : BraidingSymbols A where
  R := R
  invR a b c := S b a c
  mul_inv := rows
  inv_mul a b c := cols b a c
  hexagon_forward a b c d e g i j n o := by
    have eq := congrArg (fun t => component t d
      (N.pure _ (L c) e c d j (N.pure (L a) (L b) a b e i (lineOne a) (lineOne b)) (lineOne c)))
      (fwd (L a) (L b) (L c))
    rw [forward_outer,forward_inner] at eq
    have h := congrArg (N.readRight b c a d (g,n,o)) eq
    simpa only [PathCoefficients.right] using h
  hexagon_reverse a b c d f g u v n o := by
    have eq := congrArg (fun t => component t d
      (N.pure (L a) _ a f d v (lineOne a) (N.pure (L b) (L c) b c f u (lineOne b) (lineOne c))))
      (rev (L a) (L b) (L c))
    rw [reverse_outer,reverse_inner] at eq
    have h := congrArg (N.readLeft c a b d (g,n,o)) eq
    simpa only [PathCoefficients.left] using h

end CrossingMatrix

namespace BraidingSymbols
open CrossingMatrix
variable {A : N.Recoupling k} (B : BraidingSymbols A)

theorem forward : ForwardHexagon A B.R := by
  intro X Y Z
  apply N.leftTriple_hom_ext
  intro a b c d e i j x y z
  by_cases h : N.allows a b e i ∧ N.allows e c d j
  · rw [forward_outer A B.R X Y Z a b c d e ⟨i,h.1⟩ ⟨j,h.2⟩,
        forward_inner A B.R X Y Z a b c d e ⟨i,h.1⟩ ⟨j,h.2⟩]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun o _ => ?_
    rw [B.hexagon_forward a b c d e g ⟨i,h.1⟩ ⟨j,h.2⟩ n o]
  · rcases not_and_or.mp h with hi | hj <;> simp [pure, *]

theorem reverse : ReverseHexagon A B.R := by
  intro X Y Z
  apply N.rightTriple_hom_ext
  intro a b c d f u v x y z
  by_cases h : N.allows b c f u ∧ N.allows a f d v
  · rw [reverse_outer A B.R X Y Z a b c d f ⟨u,h.1⟩ ⟨v,h.2⟩,
        reverse_inner A B.R X Y Z a b c d f ⟨u,h.1⟩ ⟨v,h.2⟩]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun o _ => ?_
    rw [B.hexagon_reverse a b c d f g ⟨u,h.1⟩ ⟨v,h.2⟩ n o]
  · rcases not_and_or.mp h with hu | hv <;> simp [pure, *]

end BraidingSymbols
end CatLib.FusionMultiplicity.Rules
