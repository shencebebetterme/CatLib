module

public import CatLib.TQFT.LinkNaturality

/-!
# Cabling, relabeling and reversal of chosen components

A diagram with labels `ι` can be evaluated inside the ribbon category
on a new alphabet `κ`. This substitutes an arbitrary signed word for
each label, including all of its positive and negative occurrences.
With one label per component this gives independent changes of orientation.
Using repeated labels changes all the corresponding components together.

See Turaev, *Quantum Invariants of Knots and 3-Manifolds*, I, on reversing
orientations and taking dual colors.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.LinkDiagram
open RibbonTangle
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*}
local notation "T" => RibbonTangle (NoCoupons κ)

/-- Replace color `a` by the entire signed ribbon word `B a`. This is
evaluation in the presented ribbon category on the new alphabet. -/
def substitute (B : ι → Word κ) (L : LinkDiagram ι) : LinkDiagram κ :=
  (value (fun a => (⟨B a⟩ : T)) (Ribbons.ribbon FramedMove) L).asHom

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (V : κ → C) (r : RibbonStructure C)

/-- Evaluation after cabling equals evaluation on the cabled colors,
`RT_V(L[B]) = RT_(a ↦ ⟦B a⟧)(L)`. -/
theorem value_substitute (B : ι → Word κ) (L : LinkDiagram ι) :
    value V r (substitute B L) = value (fun a => Word.eval V (B a)) r L := by
  have h := value_natural (Ribbons.ribbon FramedMove) r (evaluate V r (noCoupons V))
    (evaluate_twist V r (noCoupons V)) (fun a => (⟨B a⟩ : T))
    (fun a => Word.eval V (B a)) (fun _ => Iso.refl _) L
  change 𝟙 _ ≫ (value V r (substitute B L)).asHom =
    (value (fun a => Word.eval V (B a)) r L).asHom ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact End.ext h

/-- Substituting the positive generators acts as the identity on closed
diagrams. This equality holds in the quotient itself. -/
@[simp] theorem substitute_id (L : LinkDiagram ι) :
    substitute (fun a : ι => .of (.up a)) L = L := by
  let D := RibbonTangle (NoCoupons ι)
  let V₀ := strand (NoCoupons ι)
  let r₀ : RibbonStructure D := Ribbons.ribbon FramedMove
  obtain ⟨e, ⟨he, _⟩, _⟩ := universal r₀ V₀ (noCoupons V₀) (𝟭 D)
    (fun _ => rfl) (fun _ => Iso.refl _) (fun c => nomatch c)
  have hε := he.unit
  change 𝟙 _ ≫ e.hom.app (𝟙_ D) = 𝟙 _ at hε
  rw [Category.id_comp] at hε
  have h := e.hom.naturality L
  erw [hε, Category.comp_id, Category.id_comp] at h
  exact h

/-- Composing two word substitutions expands the inner words by the
outer ones, retaining their bracketing and signs. -/
theorem substitute_substitute {τ : Type*} (B : ι → Word κ) (A : κ → Word τ)
    (L : LinkDiagram ι) :
    substitute A (substitute B L) =
      substitute (fun i => (Word.eval (fun j => (⟨A j⟩ : RibbonTangle (NoCoupons τ))) (B i)).word) L :=
  congrArg End.asHom (value_substitute (fun j => (⟨A j⟩ : RibbonTangle (NoCoupons τ)))
    (Ribbons.ribbon FramedMove) B L)

/-- Reverse the indexed components selected by `p` and keep the remaining
labels unchanged. A positive occurrence of a selected label becomes negative. -/
def reorient (p : ι → Bool) (L : LinkDiagram ι) : LinkDiagram ι :=
  substitute (fun a => .of (if p a then .down a else .up a)) L

/-- Reversing a set of components twice recovers the same diagram class. -/
@[simp] theorem reorient_twice (p : ι → Bool) (L : LinkDiagram ι) :
    reorient p (reorient p L) = L := by
  rw [reorient, reorient, substitute_substitute]
  refine Eq.trans (congrArg (fun B => substitute B L) ?_) (substitute_id L)
  funext a
  let x : Word ι := .of (if p a then .down a else .up a)
  cases ha : p a with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    change x = _
    simp [x, ha]
  | true =>
    simp only [ite_true]
    change x.reverse = _
    simp [x, ha, Word.reverse, Strand.flip]

/-- Reversing the specified components and dualizing exactly their colors
preserves the RT value. The colors may repeat, and the diagram may be linked. -/
theorem value_reorient (p : κ → Bool) (L : LinkDiagram κ) :
    value (fun a => if p a then (V a)ᘁ else V a) r (reorient p L) = value V r L := by
  rw [reorient, value_substitute]
  apply value_iso
  intro a
  cases ha : p a with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    change V a ≅ (if p a then (V a)ᘁ else V a)
    rw [ha, ite_eq_right (by decide)]
  | true =>
    simp only [ite_true]
    change V a ≅ ((if p a then (V a)ᘁ else V a)ᘁ : C)
    rw [ha, ite_eq_left rfl]
    exact r.toBraidingTwist.toPivotal.iso.app (V a)

end CatLib.TQFT.LinkDiagram
