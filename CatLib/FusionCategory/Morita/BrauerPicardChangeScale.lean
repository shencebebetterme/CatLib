/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:31:07 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange

/-! # Scalar equivariance of changes of balanced pairings
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.Cell

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M N Q L R P M' N' Q' L' R' P' : BrauerPicard k C}
    {U : Pairing M N L} {V : Pairing L Q P} {W : Pairing N Q R} {S : Pairing M R P}
    {U' : Pairing M' N' L'} {V' : Pairing L' Q' P'}
    {W' : Pairing N' Q' R'} {S' : Pairing M' R' P'}
    {j : Change M M'} {l : Change N N'} {t : Change Q Q'} {g : Change L L'}
    {h : Change R R'} {v : Change P P'}
    (a : Square U U' j l g) (b : Square V V' g t v)
    (c : Square W W' l t h) (d : Square S S' j h v)

local notation "ff" => v.toEquivalence.fullyFaithfulFunctor

/-- Pull an actual cell back along four changes of pairing. -/
def pull (w : Cell U' V' W' S') : Cell U V W S :=
  ⟨_,a.pull_compatible b c d ff w.val w.property⟩

/-- Replacing the module representatives is the identity on the
scalar action on the third homotopy group. -/
theorem pull_smul (w : Cell U' V' W' S') (z : kˣ) :
    pull a b c d (z • w) = z • pull a b c d w := by
  let : v.toEquivalence.functor.Linear k := P.val.functor_linear P'.val v.functor
  apply Subtype.ext
  apply Iso.ext
  apply NatTrans.ext
  funext i
  obtain ⟨m,n,q⟩ := i
  apply (ff).map_injective
  apply (cancel_mono (c.rhsIso d m n q).hom).mp
  erw [smul_app,Functor.map_units_smul,Linear.units_smul_comp,
    a.pull_comm b c d ff (z • w).val m n q,a.pull_comm b c d ff w.val m n q,
    smul_app,Linear.comp_units_smul]

end CatLib.BrauerPicard.Cell
