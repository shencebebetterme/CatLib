/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:03:31 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedAssociativity
public import CatLib.TwoCategory.Modules.Relative.AssociatorCells
public import CatLib.TwoCategory.Modules.Relative.Tensor
public import CatLib.TwoCategory.Gray.Monoid
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # The associator of bimodule categories as a pseudonatural equivalence

Compare the identity and composition pastings on pure triples. Each
pasting preserves the pointwise identifications, so density forces the
two natural transformations to agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory TwoCategory.Gray MarkedFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

namespace MarkedFamily
variable {k C} {I : Type*} {M : MarkedFamily k I C C}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C}

/-- Mark the images of all the points under a functor. -/
def image (M : MarkedFamily k I C C) (F : M.base ⟶ N) : MarkedFamily k I C C :=
  ⟨N, fun i => F.obj.toFunctor.obj (M.pt i)⟩

/-- A functor with its tautological pointwise identifications. -/
def lift (M : MarkedFamily k I C C) (F : M.base ⟶ N) : Arrow M (M.image F) :=
  ⟨F, fun _ => Iso.refl _⟩

end MarkedFamily

local notation "T" => relativeTensorFunctor k C C C

/-- The associator is a strong transformation between the left and
right iterates of the relative product pseudofunctor. Its components
are the chosen bimodule equivalences. -/
def associatorTrans : Pseudofunctor.StrongTrans (tensorLeft (T)) (tensorRight (T)) where
  app X := (relativeAssociator X.1.1 X.1.2 X.2).hom
  naturality f := relativeAssociatorNatural f.1.1 f.1.2 f.2
  naturality_naturality s := relativeAssociatorNatural_naturality s.1.1 s.1.2 s.2
  naturality_id X := by
    let I := (X.1.1.carrier × X.1.2.carrier) × X.2.carrier
    let M : MarkedFamily k I C C := ⟨X.1.1, fun i => i.1.1⟩
    let N : MarkedFamily k I C C := ⟨X.1.2, fun i => i.1.2⟩
    let P : MarkedFamily k I C C := ⟨X.2, fun i => i.2⟩
    let a := Arrow.assoc M N P
    let l := (Cell.assocNatural (Arrow.id M) (Arrow.id N) (Arrow.id P)).trans
      ((Cell.tripleIdRight M N P).pre a)
    let r := ((Cell.tripleIdLeft M N P).post a).trans
      ((Cell.leftUnitor a).trans (Cell.rightUnitor a).symm)
    exact congrArg Iso.hom (l.eq_of_dense r (X.1.1.triple_dense X.1.2 X.2) (fun _ => rfl))
  naturality_comp {X Y Z} f g := by
    let I := (X.1.1.carrier × X.1.2.carrier) × X.2.carrier
    let M : MarkedFamily k I C C := ⟨X.1.1, fun i => i.1.1⟩
    let N : MarkedFamily k I C C := ⟨X.1.2, fun i => i.1.2⟩
    let P : MarkedFamily k I C C := ⟨X.2, fun i => i.2⟩
    let F := M.lift (N := Y.1.1) f.1.1
    let G := N.lift (N := Y.1.2) f.1.2
    let H := P.lift (N := Y.2) f.2
    let F' := (M.image (N := Y.1.1) f.1.1).lift (N := Z.1.1) g.1.1
    let G' := (N.image (N := Y.1.2) f.1.2).lift (N := Z.1.2) g.1.2
    let H' := (P.image (N := Y.2) f.2).lift (N := Z.2) g.2
    let l := (Cell.assocNatural (F.comp F') (G.comp G') (H.comp H')).trans
      ((Cell.tripleCompRight F G H F' G' H').pre (Arrow.assoc M N P))
    let r := Cell.pastTwo F G H F' G' H'
    exact congrArg Iso.hom (l.eq_of_dense r (X.1.1.triple_dense X.1.2 X.2) (fun _ => rfl))

end CatLib.FiniteSemisimpleBimoduleCategory
