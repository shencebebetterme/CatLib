/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:46 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.CapMate
public import CatLib.TwoCategory.StateSum.Pivotal.MateProduct
public import CatLib.TwoCategory.StateSum.Pivotal.TurnOpposite

/-! # The two open twists of a bent strand

We use the adjoint coordinates for the surface ribbon condition of
Douglas–Reutter, Definition 2.2.4 C8. The two object mates are written
`p = f#` and `r = (f*)#`. With the planar adjoint of `r` as the other
bend of `f`, the twist `r* ⟶ p` inserts the bent unit of `f*` and
contracts against the planar cap of `r`. The other twist is compared
with its mate. No endomorphism or trace is part of the ribbon test.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (S : Surface G) {X Y : B} {f : X ⟶ Y}

/-- Bend the unit of `f ⊣ f*` to obtain `𝟙 X# ⟶ (f*)# ≫ f#`. -/
abbrev cup (a : Ambi f) :=
  a.turnCup (S.sharp X X) (objectMate_id (S.positive X))
    (objectMate_comp (S.positive X) (S.positive Y) (S.positive X) f a.star)

/-- Bend the counit of `f* ⊣ f` to obtain `(f*)# ≫ f# ⟶ 𝟙 X#`. -/
abbrev cap (a : Ambi f) :=
  a.turnCap (S.sharp X X) (objectMate_id (S.positive X))
    (objectMate_comp (S.positive X) (S.positive Y) (S.positive X) f a.star)

/-- The transported triangles at the strand `f#`. -/
structure BentTriangles : Prop where
  left {X Y : B} (f : X ⟶ Y) :
    leftZigzag (S.cup (S.planar.dual f).flip) (S.cap (S.planar.dual f)) =
      (λ_ ((S.sharp X Y).obj f)).hom ≫ (ρ_ _).inv
  right {X Y : B} (f : X ⟶ Y) :
    rightZigzag (S.cup (S.planar.dual f)) (S.cap (S.planar.dual f).flip) =
      (ρ_ ((S.sharp X Y).obj f)).hom ≫ (λ_ _).inv

/-- C8 in adjoint coordinates. The two directions use the same choice
of adjoints, with the two adjunctions exchanged on the reverse strand. -/
def Ribbon : Prop :=
  ∀ {X Y : B} (f : X ⟶ Y),
    (S.planar.dual ((S.sharp X Y).obj f)).Ribbon (S.cup (S.planar.dual f))
      (S.planar.dual ((S.sharp Y X).obj (S.planar.dual f).star))
      (S.cup (S.planar.dual f).flip)

end CatLib.TwoCategory.StateSum.Surface
