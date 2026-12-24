/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:35:41 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Anticommuting
public import CatLib.CategoryTheory.Homological.Relative.ExtensionMaps
public import CatLib.CategoryTheory.Homological.Relative.TensorResolution

/-! # Exchanging the two factors of an allowable tensor grid

These two sequences of connecting maps anticommute in every degree.
No braiding or symmetry is used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
variable {P : Augmented C} (r : P.Resolves U)
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i
open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [MonoidalCategory D] [U.Monoidal]

namespace RelativeExtension

/-- Tensor an allowable extension on the right. -/
def right (S : RelativeExtension U W Z) (Y : C) : RelativeExtension U (W ⊗ Y) (Z ⊗ Y) where
  middle := S.middle ⊗ Y
  i := S.i ▷ Y
  q := S.q ▷ Y
  seq := by
    let := S.seq.split
    let := (tensorRightAdjunction Y Yᘁ).isLeftAdjoint
    let := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
    refine ⟨?_, S.seq.exact.map_of_exact (tensorRight Y), Allowable.split_right Y⟩
    rw [← comp_whiskerRight, S.seq.zero]
    simp

/-- Tensor an allowable extension on the left. -/
def left (S : RelativeExtension U W Z) (Y : C) : RelativeExtension U (Y ⊗ W) (Y ⊗ Z) where
  middle := Y ⊗ S.middle
  i := Y ◁ S.i
  q := Y ◁ S.q
  seq := by
    let := S.seq.split
    let := (tensorLeftAdjunction (ᘁY) Y).isLeftAdjoint
    let := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
    refine ⟨?_, S.seq.exact.map_of_exact (tensorLeft Y), Allowable.split_left Y⟩
    rw [← whiskerLeft_comp, S.seq.zero]
    simp

/-- One exchange in the rectangle of tensored extensions. -/
theorem tensor_anticommute (S : RelativeExtension U W Z) (T : RelativeExtension U X Y)
    (x : Ext (Z ⊗ Y) n) :
    (T.left W).seq.postConnect a k r (n+1) ((S.right Y).seq.postConnect a k r n x) =
    -(S.right X).seq.postConnect a k r (n+1) ((T.left Z).seq.postConnect a k r n x) :=
  AllowableExact.post_anticommute a k r (S.right X).seq (S.right T.middle).seq (S.right Y).seq
    (T.left W).seq (T.left S.middle).seq (T.left Z).seq
    (whisker_exchange S.i T.i).symm (whisker_exchange S.q T.i).symm
    (whisker_exchange S.i T.q).symm (whisker_exchange S.q T.q).symm x

end RelativeExtension

end CatLib
