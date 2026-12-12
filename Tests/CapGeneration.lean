import CatLib.TQFT.CapGeneration

/-! # Eliminate all non-atomic caps from a ribbon tangle -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib.TQFT RibbonDiagram RibbonTangle

variable {ι : Type*} {Q : Word ι → Word ι → Type*}

example (a : ι) : ofDiagram (Q := Q) (capPos (.of (.up a))) =
    ofDiagram (capNeg (.of (.up a))) :=
  (cap_down_positive a).trans (cap_down_negative a).symm

/-- The permitted syntax has a single type of bend, `cap(up a)`. -/
private inductive AtomicCaps :
    {X Y : Word ι} → RibbonDiagram Q X Y → Prop where
  | wire {X Y : Word ι} (u : X ⟶ Y) : AtomicCaps (.wire u)
  | turn (X : Word ι) (m : ℤ) : AtomicCaps (twist X m)
  | cross (X Y : Word ι) : AtomicCaps (over X Y)
  | cap (a : ι) : AtomicCaps (.cap (.of (.up a)))
  | seq {X Y Z : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q Y Z} :
      AtomicCaps f → AtomicCaps g → AtomicCaps (f.seq g)
  | tensor {X Y U V : Word ι} {f : RibbonDiagram Q X Y} {g : RibbonDiagram Q U V} :
      AtomicCaps f → AtomicCaps g → AtomicCaps (f.tensor g)

/-- Every cap has a representative in that fragment, with the same boundary. -/
private theorem cap_representative (X : Word ι) :
    ∃ g : RibbonDiagram Q (Word.reverse X ⊗ X) (𝟙_ (Word ι)),
      AtomicCaps g ∧ ofDiagram g = ofDiagram (.cap X) := by
  refine cap_induction (Q := Q)
    (fun {_ _} f => ∃ g, AtomicCaps g ∧ ofDiagram g = ofDiagram f)
    (fun u => ⟨_, .wire u, rfl⟩) (fun A m => ⟨_, .turn A m, rfl⟩)
    (fun A B => ⟨_, .cross A B, rfl⟩) (fun a => ⟨_, .cap a, rfl⟩) ?_ ?_ ?_ X
  · rintro A B C f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨_, .seq hu hv, congrArg₂ (· ≫ ·) eu ev⟩
  · rintro A B C D f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨_, .tensor hu hv, congrArg₂ (· ⊗ₘ ·) eu ev⟩
  · rintro A B f g h ⟨u, hu, eu⟩
    exact ⟨u, hu, eu.trans h⟩

example (a b : ι) :
    ∃ g : RibbonDiagram Q
      (Word.reverse (.tensor (.of (.down a)) (.of (.up b))) ⊗
        .tensor (.of (.down a)) (.of (.up b))) (𝟙_ (Word ι)),
      AtomicCaps g ∧ ofDiagram g = ofDiagram (.cap (.tensor (.of (.down a)) (.of (.up b)))) :=
  cap_representative _

#print axioms oppositeCap_up
#print axioms cap_down_positive
#print axioms cap_down_negative
#print axioms cap_induction_of_letters
#print axioms cap_induction
#print axioms cap_representative
