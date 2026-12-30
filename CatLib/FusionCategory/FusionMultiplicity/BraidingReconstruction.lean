/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:32:52 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingHexagon

/-! # Braidings are exactly solutions of the two matrix hexagons

The equivalence is on braiding structures themselves, before taking any
quotient by a change of basis. The field is arbitrary, the associator
is fixed, and no rigidity or restriction on multiplicities is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
open MonoidalCategory CrossingMatrix
set_option maxHeartbeats 550000

namespace BraidingSymbols
variable {A : N.Recoupling k} (B : BraidingSymbols A)

/-- The inverse matrix indexed as a crossing in reversed inputs. -/
abbrev inverseMatrix : N.CrossingMatrix k := fun a b c => B.invR b a c

/-- Extend the trivalent matrices to all finite graded vector spaces. -/
@[instance_reducible] def braiding : BraidedCategory A.Space where
  braiding X Y :=
    ⟨map B.R X Y, map B.inverseMatrix Y X,
      (map_comp_iff B.R B.inverseMatrix).mpr B.mul_inv X Y,
      (map_comp_iff B.inverseMatrix B.R).mpr (fun a b c => B.inv_mul b a c) Y X⟩
  braiding_naturality_right X _ _ f := naturality B.R (𝟙 X) f
  braiding_naturality_left f Z := naturality B.R f (𝟙 Z)
  hexagon_forward := B.forward
  hexagon_reverse := B.reverse

end BraidingSymbols

namespace Recoupling
variable (A : N.Recoupling k) (b : BraidedCategory A.Space)

/-- The underlying natural crossing on graded vector spaces. -/
def cross (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor Y X :=
  (@BraidedCategory.braiding A.Space _ _ b X Y).hom

/-- The inverse natural crossing in reversed inputs. -/
def uncross (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor Y X :=
  (@BraidedCategory.braiding A.Space _ _ b Y X).inv

theorem map_cross : map (CrossingMatrix.read (A.cross b)) = A.cross b :=
  map_read _ fun {_ _ _ _} f g => @BraidedCategory.braiding_naturality A.Space _ _ b _ _ _ _ f g

theorem map_uncross : map (CrossingMatrix.read (A.uncross b)) = A.uncross b :=
  map_read _ fun {_ _ _ _} f g => @BraidedCategory.braiding_inv_naturality A.Space _ _ b _ _ _ _ f g

/-- Extract the two crossing matrices from an arbitrary braiding. -/
def braidingSymbols : BraidingSymbols A :=
  symbols A (CrossingMatrix.read (A.cross b)) (CrossingMatrix.read (A.uncross b))
    ((map_comp_iff _ _).mp (by
      rw [map_cross,map_uncross]
      exact fun X Y => (@BraidedCategory.braiding A.Space _ _ b X Y).hom_inv_id))
    ((map_comp_iff _ _).mp (by
      rw [map_uncross,map_cross]
      exact fun X Y => (@BraidedCategory.braiding A.Space _ _ b Y X).inv_hom_id))
    (by
      unfold ForwardHexagon
      rw [map_cross]
      exact @BraidedCategory.hexagon_forward A.Space _ _ b)
    (by
      unfold ReverseHexagon
      rw [map_cross]
      exact @BraidedCategory.hexagon_reverse A.Space _ _ b)

/-- Braidings on a fixed recoupling are precisely the numerical R-symbols. -/
def braidingEquiv : BraidedCategory A.Space ≃ BraidingSymbols A where
  toFun := A.braidingSymbols
  invFun := BraidingSymbols.braiding
  left_inv b := by
    let c := (A.braidingSymbols b).braiding
    have eq : @BraidedCategory.braiding A.Space _ _ c = @BraidedCategory.braiding A.Space _ _ b := by
      funext X Y
      apply Iso.ext
      exact congrFun (congrFun (A.map_cross b) X) Y
    change c = b
    clear_value c
    cases b
    cases c
    congr
  right_inv B := BraidingSymbols.ext (read_map B.R)

theorem hasBraidingMatrices : A.HasBraidingMatrices b (A.braidingEquiv b).R :=
  read_vertex (A.cross b)

end Recoupling

theorem BraidingSymbols.hasBraidingMatrices {A : N.Recoupling k} (B : BraidingSymbols A) :
    A.HasBraidingMatrices (A.braidingEquiv.symm B) B.R :=
  vertex B.R

end CatLib.FusionMultiplicity.Rules
