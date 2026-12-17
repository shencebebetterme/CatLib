/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:55:42 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Symmetry
public import CatLib.TwoCategory.Gray.Ordered

/-! # Braidings on ordered Gray monoids

In a thin Gray monoid, an arrow `XY ⟶ YX` for every pair suffices to
construct a normalized symmetric braiding. In a partially ordered monoid
this means that admitting a braiding is equivalent to commutativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Thin
variable [Quiver.IsThin B] [∀ X Y : B, Quiver.IsThin (X ⟶ Y)]
    (β : ∀ X Y : B, G.obj X Y ⟶ G.obj Y X)

/-- The two paths around every pseudonaturality square agree by thinness. -/
def crossing : Crossing G where
  app x := β x.1 x.2
  naturality _ := eqToIso (Subsingleton.elim _ _)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Cancellation of two successive crossings is forced. -/
def cancel (c d : Crossing G) : c.Cancellation d where
  cell _ _ := eqToIso (Subsingleton.elim _ _)
  natural _ _ := Iso.ext (Subsingleton.elim _ _)

/-- All hexagons commute and have invertible comparisons. -/
def hexagons (c : Crossing G) : c.Hexagons where
  R _ _ _ := eqToIso (Subsingleton.elim _ _)
  S _ _ _ := eqToIso (Subsingleton.elim _ _)
  naturalR _ _ _ := Iso.ext (Subsingleton.elim _ _)
  naturalS _ _ _ := Iso.ext (Subsingleton.elim _ _)

/-- The existence of the arrows `XY ⟶ YX` supplies the braiding. -/
def braiding : Braiding G where
  crossing := ⟨crossing β,crossing β,cancel _ _,cancel _ _⟩
  hex := hexagons _
  coherent := {
    right := fun _ _ _ _ => Iso.ext (Subsingleton.elim _ _)
    left := fun _ _ _ _ => Iso.ext (Subsingleton.elim _ _)
    mixed := fun _ _ _ _ => Iso.ext (Subsingleton.elim _ _)
    breen := fun _ _ _ => Iso.ext (Subsingleton.elim _ _) }

/-- In a thin Gray monoid every braiding admits a symmetry. -/
def symmetry (b : Braiding G) : Symmetry b where
  contraction := cancel _ _
  right _ _ _ := Iso.ext (Subsingleton.elim _ _)
  left _ _ _ := Iso.ext (Subsingleton.elim _ _)
  triple _ _ := Iso.ext (Subsingleton.elim _ _)

omit [Strict B] in
theorem identity {X Y : B} {f g : X ⟶ Y} (i : f ≅ g) : IsIdentity i :=
  ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩

/-- Every forward crossing and each hexagon has the expected unit value. -/
theorem normalized (b : Braiding G) : b.UnitNormalized :=
  ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
   fun _ _ => identity _, fun _ _ => identity _, fun _ _ => identity _,
   fun _ _ => identity _, fun _ _ => identity _, fun _ _ => identity _⟩

end Thin

namespace Ordered
variable {P : Type*} [Preorder P] [Monoid P] [MulLeftMono P] [MulRightMono P]

local instance commOrderedThin : Quiver.IsThin (LocallyDiscrete P) := fun _ _ =>
  ⟨fun _ _ => Discrete.ext (Subsingleton.elim _ _)⟩

/-- A commutative preordered monoid has a braiding with component
`homOfLE (c x y).le` at `(x,y)`. -/
def braidingOfComm (c : ∀ x y : P, x * y = y * x) : Braiding (gray P) :=
  Thin.braiding (G := gray P) fun x y => ⟨homOfLE (c x.as y.as).le⟩

/-- The canonical braiding is symmetric. -/
def symmetryOfComm (c : ∀ x y : P, x * y = y * x) : Symmetry (braidingOfComm c) :=
  Thin.symmetry _

/-- The canonical braiding has the strict unit normalization. -/
theorem normalizedOfComm (c : ∀ x y : P, x * y = y * x) : (braidingOfComm c).UnitNormalized :=
  Thin.normalized _

/-- Conversely, over a partial order every braiding forces commutativity. -/
theorem braiding_iff (K : Type*) [PartialOrder K] [Monoid K] [MulLeftMono K] [MulRightMono K] :
    Nonempty (Braiding (gray K)) ↔ ∀ x y : K, x * y = y * x := by
  constructor
  · rintro ⟨b⟩ x y
    exact le_antisymm (leOfHom (b.component ⟨x⟩ ⟨y⟩).hom.as)
      (leOfHom (b.component ⟨x⟩ ⟨y⟩).inv.as)
  · exact fun c => ⟨braidingOfComm c⟩

end Ordered
end CatLib.TwoCategory.Gray
