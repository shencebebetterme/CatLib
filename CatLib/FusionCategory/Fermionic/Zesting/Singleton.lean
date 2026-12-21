/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:17:19 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.TwiceScalar
public import CatLib.FusionCategory.Fermionic.Zesting.Trivial

/-! # The homogeneous inclusion in the next marked closure -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ}
namespace Marked
open Functor.LaxMonoidal
variable (M : Marked B)
local notation "H" => isFermion M.i
def inc : Piece (isFermion M.i) ⥤ M.step.X.C := includePiece (H) M.X.nd
instance : M.inc.Braided := inferInstanceAs (includePiece (H) M.X.nd).Braided
instance : M.inc.Additive := inferInstanceAs (includePiece (H) M.X.nd).Additive
instance : M.inc.Linear ℂ := inferInstanceAs ((includePiece (H) M.X.nd).Linear ℂ)
instance : M.inc.Full := inferInstanceAs (includePiece (H) M.X.nd).Full
instance : M.inc.Faithful := inferInstanceAs (includePiece (H) M.X.nd).Faithful
local notation "J" => M.inc
open Functor.Monoidal

def lineIso : fermion M.step.i ≅ (J).obj (line (H)) := Iso.refl _

def singleton : Piece (isFermion M.i) ⥤ M.step.P where
  obj X := ⟨X.odd,(J).obj X,mono_image (Plain.degree_piece
    (hf := H) ⟨X.odd,X.obj,X.degree⟩) M.lineIso⟩
  map u := Plain.lift ((J).map u)
  map_id X := Plain.ext ((J).map_id X)
  map_comp u v := Plain.ext ((J).map_comp u v)

instance : M.singleton.Additive where
  map_add {_ _ u v} := Plain.ext ((J).map_add (f := u) (g := v))
instance : M.singleton.Linear ℂ where
  map_smul u z := Plain.ext ((J).map_smul z u)

def singletonFF : M.singleton.FullyFaithful where
  preimage u := (J).preimage (Plain.hom u)
  map_preimage u := Plain.ext ((J).map_preimage (Plain.hom u))
  preimage_map u := (J).preimage_map u

instance singletonMonoidal : M.singleton.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Plain.iso (εIso (J))
  μIso := fun X Y => Plain.iso (μIso (J) X Y)
  μIso_hom_natural_left := fun u Y => Plain.ext (μ_natural_left (J) u Y)
  μIso_hom_natural_right := fun X v => Plain.ext (μ_natural_right (J) X v)
  associativity := fun X Y Z => Plain.ext (Functor.LaxMonoidal.associativity (J) X Y Z)
  left_unitality := fun X => Plain.ext (Functor.LaxMonoidal.left_unitality (J) X)
  right_unitality := fun X => Plain.ext (Functor.LaxMonoidal.right_unitality (J) X) }

instance : M.singleton.Braided where
  braided X Y := Plain.ext (Functor.LaxBraided.braided (F := J) X Y)

abbrev double := Plain.twice (isFermion M.step.i) M.lineIso

abbrev pairData :=
  Plain.twiceScalar (isFermion M.step.i) M.lineIso (isFermion M.i).square.some

def two : M.P ⥤ M.step.step.P := M.double ⋙ M.step.singleton

def twoData : Scalar M.two Plain.odd (-1 * 1) (-Complex.I * 1) :=
  M.pairData.comp (Scalar.ordinary M.step.singleton Piece.odd) (fun _ => rfl)

theorem hits (j : SimpleClass M.step.step.X.C) :
    ∃ Y : M.P, Simple Y.obj ∧ Nonempty ((M.two.obj Y).obj ≅ j.rep) := by
  obtain ⟨k,rfl⟩ := (labels (isFermion M.step.i) M.step.X.nd).surjective j
  obtain ⟨l,rfl⟩ := (labels (H) M.X.nd).surjective k
  let Y := Plain.tag (H) l
  let a : M.double.obj Y ≅ label (isFermion M.step.i) (labels (H) M.X.nd l) :=
    Piece.iso (repIso (H) M.X.nd l).symm
  exact ⟨Y,l.simple_rep,⟨(includePiece (isFermion M.step.i) M.step.X.nd).mapIso a ≪≫
    (repIso (isFermion M.step.i) M.step.X.nd _).symm⟩⟩

end Marked
end CatLib.Fermionic.Zest