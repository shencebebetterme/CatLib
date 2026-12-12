module

public import CatLib.TQFT.RibbonTangle

/-!
# The Reshetikhin–Turaev value of a closed ribbon diagram

Take the empty coupon signature and the empty incoming and outgoing words.
The value is an actual endomorphism of the tensor unit. The results here
concern the presented diagram category and the indicated changes of cut.
See Reshetikhin–Turaev, *Ribbon graphs and their invariants derived from
quantum groups*, and Turaev, *Quantum Invariants of Knots and 3-Manifolds*, I.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT
open RibbonDiagram
set_option backward.isDefEq.respectTransparency false

/-- Conjugating `f ⊗ₘ g` by the unitor on `𝟙` gives the composite `g ≫ f`. -/
theorem split_unit {C : Type*} [Category* C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = g ≫ f := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The signature with colors `ι` and no coupons at any boundary. -/
abbrev NoCoupons (ι : Type*) : Word ι → Word ι → Type := fun _ _ => Empty

/-- A colored framed link diagram is an arrow `𝟙 ⟶ 𝟙` with no coupons. -/
abbrev LinkDiagram (ι : Type*) :=
  𝟙_ (RibbonTangle (NoCoupons ι)) ⟶ 𝟙_ (RibbonTangle (NoCoupons ι))

namespace LinkDiagram
variable {ι : Type*} {X Y : Word ι}
local notation "I" => 𝟙_ (RibbonTangle (NoCoupons ι))
local notation "D" => RibbonDiagram (NoCoupons ι)

/-- The empty link `𝟙 (𝟙_ _)`. -/
def empty : LinkDiagram ι := 𝟙 I

/-- Form the split union by juxtaposition and identify `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
def split (L M : LinkDiagram ι) : LinkDiagram ι := (λ_ I).inv ≫ (L ⊗ₘ M) ≫ (λ_ I).hom

/-- Close every output of `f : X ⟶ X` to its corresponding input. -/
def closure (f : D X X) : LinkDiagram ι := RibbonTangle.ofDiagram f.leftTrace

/-- A cable on the word `X` with `m` full turns. For a letter this is an unknot. -/
def cable (X : Word ι) (m : ℤ) : LinkDiagram ι := closure (twist X m)

/-- The `m`-framed unknot on the positive color `i`. -/
def unknot (i : ι) (m : ℤ) : LinkDiagram ι := cable (.of (.up i)) m

/-- The Hopf closure of the positive two-strand braid `σ₁²`. -/
def hopf (X Y : Word ι) : LinkDiagram ι := closure ((over X Y).seq (over Y X))

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (F : ι → C) (r : RibbonStructure C)

/-- The unique assignment on the empty signature. -/
abbrev noCoupons : Planar.Assignment F (NoCoupons ι) := fun q => nomatch q

/-- The RT value `RT(L) ∈ End(𝟙_ C)` of the diagram class `L`. -/
def value (L : LinkDiagram ι) : End (𝟙_ C) :=
  End.of ((RibbonTangle.evaluate F r (noCoupons F)).map L)

@[simp] theorem value_empty : value F r empty = 1 := rfl

/-- The value of a split union is the product of the separate values. -/
theorem value_split (L M : LinkDiagram ι) :
    value F r (split L M) = value F r L * value F r M := by
  rw [split, split_unit]
  apply End.ext
  exact (RibbonTangle.evaluate F r (noCoupons F)).map_comp M L

/-- A closed braid or tangle has value `tr(⟦f⟧)`. -/
theorem value_closure (f : D X X) :
    value F r (closure f) = r.trace (eval F r (noCoupons F) f) := by
  apply End.ext
  exact Planar.eval_leftTrace F r.toBraidingTwist.toPivotal (assignment F r (noCoupons F)) f

/-- Move the cut across any part `f : X ⟶ Y` of the closed diagram. -/
theorem value_cyclic (f : D X Y) (g : D Y X) :
    value F r (closure (f.seq g)) = value F r (closure (g.seq f)) := by
  rw [value_closure, value_closure]
  exact r.trace_cyclic (eval F r (noCoupons F) f) (eval F r (noCoupons F) g)

/-- Change both the side of the closure and the cut, `trₗ(f ≫ g) = trᵣ(g ≫ f)`. -/
theorem value_changeCut (f : D X Y) (g : D Y X) :
    value F r (closure (f.seq g)) =
      value F r (RibbonTangle.ofDiagram (g.seq f).rightTrace) := by
  apply End.ext
  exact Planar.eval_changeCut F r.toBraidingTwist.toPivotal (assignment F r (noCoupons F))
    r.isTraceSpherical f g

/-- Reverse the closed block by taking its mate, with dualized colors. -/
theorem value_mate (f : D X X) :
    value F r (closure f.mate) = value F r (closure f) := by
  rw [value_closure, value_closure]
  unfold eval
  rw [Planar.eval_mate, Word.mate_eq]
  exact (r.trace_conjugate (Word.reversal F r.toBraidingTwist.toPivotal X).symm _).trans
    (r.trace_mate _)

theorem value_cable (X : Word ι) (m : ℤ) :
    value F r (cable X m) = r.framedUnknot (Word.eval F X) m := value_closure F r _

/-- Reversing a cable dualizes its labels without changing the framing `m`. -/
theorem value_reverse (X : Word ι) (m : ℤ) :
    value F r (cable (Word.reverse X) m) = value F r (cable X m) := by
  rw [value_cable, value_cable, r.framedUnknot_iso (Word.reversal F r.toBraidingTwist.toPivotal X),
    r.framedUnknot_dual]

theorem value_unknot (i : ι) (m : ℤ) :
    value F r (unknot i m) = r.framedUnknot (F i) m := value_cable F r _ m

/-- The positive Hopf diagram evaluates on the two actual colors `⟦X⟧, ⟦Y⟧`. -/
theorem value_hopf (X Y : Word ι) :
    value F r (hopf X Y) = r.positiveHopf (Word.eval F X) (Word.eval F Y) :=
  value_closure F r _

end LinkDiagram
end CatLib.TQFT
