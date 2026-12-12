module

public import CatLib.TQFT.RibbonTangle

/-!
# Generating every cap from upward letters

In the presented ribbon category, a cap on a downward letter is the
positive twist and crossing into the cap on the upward letter. Tensor
caps then follow by nesting, and the empty cap is a unitor. This
reduces comparison of all evaluations `X⁺ ⊗ X ⟶ 𝟙` to a test on
the original colors.

See Reshetikhin–Turaev, *Ribbon graphs and their invariants derived
from quantum groups*, §§2–3, and EGNO, *Tensor Categories*, §8.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.RibbonTangle
open RibbonDiagram

variable {ι : Type*} {Q : Word ι → Word ι → Type*}

/-- For a single positive letter `U`, `U⁺⁺ = U` holds definitionally.
Consequently the transport wire in the opposite cap contributes an identity. -/
theorem oppositeCap_up (a : ι) :
    ofDiagram (Q := Q) (Planar.oppositeCap (.of (.up a))) =
      ofDiagram (Planar.cap (.of (.down a))) := by
  let U : RibbonTangle Q := ⟨.of (.up a)⟩
  let D : RibbonTangle Q := ⟨.of (.down a)⟩
  change (𝟙 U ▷ D) ≫ ofDiagram (Planar.cap (.of (.down a))) = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

/-- The negative letter needs no additional cap generator. For `U = up a`,
`cap(U⁺) = (θ_U ▷ U⁺) ≫ β(U,U⁺) ≫ cap(U)`. -/
theorem cap_down_positive (a : ι) :
    ofDiagram (Q := Q) (capPos (.of (.up a))) =
      ofDiagram (Planar.cap (.of (.down a))) :=
  (move (.capPos (.of (.up a)))).trans (oppositeCap_up a)

/-- The inverse twist and negative crossing give the same oriented cap. -/
theorem cap_down_negative (a : ι) :
    ofDiagram (Q := Q) (capNeg (.of (.up a))) =
      ofDiagram (Planar.cap (.of (.down a))) :=
  (move (.capNeg (.of (.up a)))).trans (oppositeCap_up a)

/-- It suffices to test the positive turn on `U = up a`, the single crossing
`β(U,U⁺)`, and the ordinary cap `U⁺ ⊗ U ⟶ 𝟙`, together with structural wires.
The property must respect both diagram compositions and equality of classes. -/
theorem cap_induction_of_letters
    (P : ∀ {X Y : Word ι}, RibbonDiagram Q X Y → Prop)
    (hwire : ∀ {X Y : Word ι} (u : X ⟶ Y), P (.wire u))
    (htwist : ∀ a : ι, P (twist (.of (.up a)) 1))
    (hover : ∀ a : ι, P (over (.of (.up a)) (.of (.down a))))
    (hcap : ∀ a : ι, P (.cap (.of (.up a))))
    (hseq : ∀ {X Y Z : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q Y Z},
      P f → P g → P (f.seq g))
    (htensor : ∀ {X Y U V : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q U V},
      P f → P g → P (f.tensor g))
    (heq : ∀ {X Y : Word ι} {f g : RibbonDiagram Q X Y}, ofDiagram f = ofDiagram g → P f → P g)
    (X : Word ι) : P (.cap X) := by
  induction X with
  | unit => exact heq (move (.bend .capUnit)).symm (hwire _)
  | of s =>
    cases s with
    | up a => exact hcap a
    | down a =>
      exact heq (cap_down_positive a)
        (hseq (htensor (htwist a) (hwire _)) (hseq (hover a) (hcap a)))
  | tensor X Y hx hy =>
    refine heq (move (.bend (.capTensor X Y))).symm ?_
    exact hseq (hwire _) <| hseq (htensor (hwire _) (hwire _)) <|
      hseq (htensor (hwire _) (htensor hx (hwire _))) <|
      hseq (htensor (hwire _) (hwire _)) hy

/-- Induction for all cap diagrams `cap X : X⁺ ⊗ X ⟶ 𝟙` when the property
is known for the structural wires, twists, crossings and upward caps. -/
theorem cap_induction
    (P : ∀ {X Y : Word ι}, RibbonDiagram Q X Y → Prop)
    (hwire : ∀ {X Y : Word ι} (u : X ⟶ Y), P (.wire u))
    (htwist : ∀ X m, P (twist X m))
    (hover : ∀ X Y, P (over X Y))
    (hcap : ∀ a : ι, P (.cap (.of (.up a))))
    (hseq : ∀ {X Y Z : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q Y Z},
      P f → P g → P (f.seq g))
    (htensor : ∀ {X Y U V : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q U V},
      P f → P g → P (f.tensor g))
    (heq : ∀ {X Y : Word ι} {f g : RibbonDiagram Q X Y}, ofDiagram f = ofDiagram g → P f → P g)
    (X : Word ι) : P (.cap X) :=
  cap_induction_of_letters P hwire (fun _ => htwist _ 1) (fun _ => hover _ _) hcap
    hseq htensor heq X

end CatLib.TQFT.RibbonTangle
