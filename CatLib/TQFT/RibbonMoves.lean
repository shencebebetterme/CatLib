module

public import CatLib.TQFT.Planar
public import CatLib.TQFT.Framing
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-!
# Oriented crossing and twist moves

A crossing of two blocks has boundary `X ⊗ Y → Y ⊗ X` for either sign.
The negative crossing evaluates to `(β_ Y X).inv`. The relations below
belong to the syntax, independent of every choice of target or colors.
Sliding an arbitrary subdiagram includes the cases of coupons, cups and caps.

See Reshetikhin and Turaev, *Ribbon graphs and their invariants derived
from quantum groups*, and EGNO, *Tensor Categories*, §§8.1 and 8.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT
universe u v t
variable {ι : Type u}

/-- Extend a typed signature `Q` by signed crossings and integer framings. -/
inductive RibbonGenerator (Q : Word ι → Word ι → Type v) :
    Word ι → Word ι → Type (max u v) where
  | coupon {X Y} (q : Q X Y) : RibbonGenerator Q X Y
  | over (X Y) : RibbonGenerator Q (X ⊗ Y) (Y ⊗ X)
  | under (X Y) : RibbonGenerator Q (X ⊗ Y) (Y ⊗ X)
  | twist (X) (m : ℤ) : RibbonGenerator Q X X

/-- Planar diagrams whose boxes may also be crossings and twists. -/
abbrev RibbonDiagram (Q : Word ι → Word ι → Type v) (X Y : Word ι) :=
  Planar (RibbonGenerator Q) X Y

variable {Q : Word ι → Word ι → Type v} {X Y Z : Word ι}
local infixr:80 " ≫ₚ " => Planar.seq
local infixr:90 " ⊗ₚ " => Planar.tensor
set_option backward.isDefEq.respectTransparency false

namespace RibbonDiagram

/-- A coupon `q : Q X Y` retains the given ordered boundaries. -/
abbrev coupon (q : Q X Y) : RibbonDiagram Q X Y := Planar.coupon (RibbonGenerator.coupon q)

/-- Positive crossing `β(X,Y)`. -/
abbrev over (X Y : Word ι) : RibbonDiagram Q (X ⊗ Y) (Y ⊗ X) := Planar.coupon (RibbonGenerator.over X Y)

/-- Negative crossing `β(Y,X)⁻¹`. -/
abbrev under (X Y : Word ι) : RibbonDiagram Q (X ⊗ Y) (Y ⊗ X) := Planar.coupon (RibbonGenerator.under X Y)

/-- A strand or block with `m` full turns, with `1` acting by the ribbon twist. -/
abbrev twist (X : Word ι) (m : ℤ) : RibbonDiagram Q X X := Planar.coupon (RibbonGenerator.twist X m)

/-- The three positive crossings `σ₁ σ₂ σ₁` with explicit changes of parentheses. -/
def braid121 (X Y Z : Word ι) : RibbonDiagram Q (X ⊗ Y ⊗ Z) (Z ⊗ Y ⊗ X) :=
  Planar.wire (α_ X Y Z).inv ≫ₚ (over X Y).right Z ≫ₚ Planar.wire (α_ Y X Z).hom ≫ₚ
    Planar.left Y (over X Z) ≫ₚ Planar.wire (α_ Y Z X).inv ≫ₚ
    (over Y Z).right X ≫ₚ Planar.wire (α_ Z Y X).hom

/-- The positive crossings `σ₂ σ₁ σ₂` with the same source and target as `braid121`. -/
def braid212 (X Y Z : Word ι) : RibbonDiagram Q (X ⊗ Y ⊗ Z) (Z ⊗ Y ⊗ X) :=
  Planar.left X (over Y Z) ≫ₚ Planar.wire (α_ X Z Y).inv ≫ₚ
    (over X Z).right Y ≫ₚ Planar.wire (α_ Z X Y).hom ≫ₚ Planar.left Z (over X Y)

end RibbonDiagram

open RibbonDiagram

/-- Elementary ribbon relations on raw diagrams. Each side has the same
input and output word, including the original parentheses. -/
inductive RibbonMove {Q : Word ι → Word ι → Type v} :
    {X Y : Word ι} → RibbonDiagram Q X Y → RibbonDiagram Q X Y → Prop where
  | over_under (X Y : Word ι) :
      RibbonMove (Q := Q) (over X Y ≫ₚ under Y X) (Planar.id (X ⊗ Y))
  | under_over (X Y : Word ι) :
      RibbonMove (Q := Q) (under X Y ≫ₚ over Y X) (Planar.id (X ⊗ Y))
  | naturality {X X' Y Y' : Word ι} (f : RibbonDiagram Q X X') (g : RibbonDiagram Q Y Y') :
      RibbonMove (f ⊗ₚ g ≫ₚ over X' Y') (over X Y ≫ₚ g ⊗ₚ f)
  | under_naturality {X X' Y Y' : Word ι} (f : RibbonDiagram Q X X') (g : RibbonDiagram Q Y Y') :
      RibbonMove (f ⊗ₚ g ≫ₚ under X' Y') (under X Y ≫ₚ g ⊗ₚ f)
  | hexagon_forward (X Y Z : Word ι) :
      RibbonMove (Q := Q)
        (Planar.wire (α_ X Y Z).hom ≫ₚ over X (Y ⊗ Z) ≫ₚ Planar.wire (α_ Y Z X).hom)
        ((over X Y).right Z ≫ₚ Planar.wire (α_ Y X Z).hom ≫ₚ Planar.left Y (over X Z))
  | hexagon_reverse (X Y Z : Word ι) :
      RibbonMove (Q := Q)
        (Planar.wire (α_ X Y Z).inv ≫ₚ over (X ⊗ Y) Z ≫ₚ Planar.wire (α_ Z X Y).inv)
        (Planar.left X (over Y Z) ≫ₚ Planar.wire (α_ X Z Y).inv ≫ₚ (over X Z).right Y)
  | yang_baxter (X Y Z : Word ι) :
      RibbonMove (Q := Q) (braid121 X Y Z) (braid212 X Y Z)
  | twist_naturality {X Y : Word ι} (f : RibbonDiagram Q X Y) (m : ℤ) :
      RibbonMove (f ≫ₚ twist Y m) (twist X m ≫ₚ f)
  | twist_zero (X : Word ι) : RibbonMove (Q := Q) (twist X 0) (Planar.id X)
  | twist_add (X : Word ι) (m n : ℤ) :
      RibbonMove (Q := Q) (twist X (m + n)) (twist X m ≫ₚ twist X n)
  | balance (X Y : Word ι) :
      RibbonMove (Q := Q) (twist (X ⊗ Y) 1)
        ((over X Y ≫ₚ over Y X) ≫ₚ twist X 1 ⊗ₚ twist Y 1)
  | twist_mate (X : Word ι) (m : ℤ) :
      RibbonMove (Q := Q) (twist X m).mate (twist (Word.reverse X) m)

variable {C : Type t} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (F : ι → C) (r : RibbonStructure C) (a : Planar.Assignment F Q)
local notation "E" => Word.eval F
local notation "P" => r.toBraidingTwist.toPivotal

namespace RibbonDiagram

/-- Given colors `F` and coupon values `a`, interpret crossings by braidings
and integer framings by the automorphism `θ^m`. -/
def assignment : Planar.Assignment F (RibbonGenerator Q)
  | _, _, .coupon q => a q
  | _, _, .over X Y => (β_ (E X) (E Y)).hom
  | _, _, .under X Y => (β_ (E Y) (E X)).inv
  | _, _, .twist X m => (r.framing m).hom.app (E X)

/-- Interpret the planar part with the pivot `θ ≫ u` of the chosen ribbon structure. -/
abbrev eval (f : RibbonDiagram Q X Y) : E X ⟶ E Y :=
  Planar.eval F P (assignment F r a) f

@[simp] theorem eval_coupon (q : Q X Y) : eval F r a (coupon q) = a q := rfl

@[simp] theorem eval_over (X Y : Word ι) :
    eval F r a (over X Y) = (β_ (E X) (E Y)).hom := rfl

@[simp] theorem eval_under (X Y : Word ι) :
    eval F r a (under X Y) = (β_ (E Y) (E X)).inv := rfl

@[simp] theorem eval_twist (X : Word ι) (m : ℤ) :
    eval F r a (twist X m) = (r.framing m).hom.app (E X) := rfl

/-- Duality transports the signed framing unchanged to the reversed boundary. -/
theorem eval_twist_mate (X : Word ι) (m : ℤ) :
    eval F r a (twist X m).mate = eval F r a (twist (Word.reverse X) m) := by
  unfold eval
  rw [Planar.eval_mate, Word.mate_eq]
  change (Word.reversal F P X).hom ≫ rightAdjointMate ((r.framing m).hom.app (E X)) ≫
    (Word.reversal F P X).inv = (r.framing m).hom.app (E (Word.reverse X))
  rw [r.framing_mate, r.framing_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end RibbonDiagram

/-- Every defining ribbon move preserves the actual morphism `⟦X⟧ ⟶ ⟦Y⟧`. -/
theorem RibbonMove.sound {f g : RibbonDiagram Q X Y} (h : RibbonMove f g) :
    eval F r a f = eval F r a g := by
  cases h with
  | over_under X Y => exact (β_ (E X) (E Y)).hom_inv_id
  | under_over X Y => exact (β_ (E Y) (E X)).inv_hom_id
  | naturality f g => exact BraidedCategory.braiding_naturality (eval F r a f) (eval F r a g)
  | under_naturality f g =>
    exact BraidedCategory.braiding_inv_naturality (eval F r a f) (eval F r a g)
  | hexagon_forward X Y Z =>
    simp only [eval, Planar.eval_seq, Planar.eval_left, Planar.eval_right]
    exact BraidedCategory.hexagon_forward (E X) (E Y) (E Z)
  | hexagon_reverse X Y Z =>
    simp only [eval, Planar.eval_seq, Planar.eval_left, Planar.eval_right]
    exact BraidedCategory.hexagon_reverse (E X) (E Y) (E Z)
  | yang_baxter X Y Z =>
    simp only [eval, braid121, braid212, Planar.eval_seq, Planar.eval_left, Planar.eval_right]
    exact BraidedCategory.yang_baxter (E X) (E Y) (E Z)
  | twist_naturality f m => exact r.framing_naturality m (eval F r a f)
  | twist_zero X => rw [eval_twist, r.framing_zero]; rfl
  | twist_add X m n => exact r.framing_add_app m n (E X)
  | balance X Y =>
    change (r.framing 1).hom.app (E X ⊗ E Y) = (doubleBraiding (E X) (E Y)).hom ≫
      ((r.framing 1).hom.app (E X) ⊗ₘ (r.framing 1).hom.app (E Y))
    rw [r.framing_one, r.tensor]
  | twist_mate X m => exact eval_twist_mate F r a X m

end CatLib.TQFT
