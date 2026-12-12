module

public import CatLib.TQFT.Bends

/-!
# Typed planar diagrams with coupons

`Planar Q X Y` has input word `X` and output word `Y`. Coupons come from a
signature `Q X Y` with the same ordered boundaries. Structural wires are
morphisms of the free monoidal category, so coherence is already available
before imposing the bend and interchange relations.

See Joyal and Street, *The geometry of tensor calculus I*, and EGNO,
*Tensor Categories*, §§2.9–2.11.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT
universe u v w t s
variable {ι : Type u}

/-- Planar syntax with composition `X → Y → Z` and juxtaposition of
ordered boundaries. No color assignment or braiding is required. -/
inductive Planar (Q : Word ι → Word ι → Type v) : Word ι → Word ι → Type (max u v) where
  | wire {X Y} (f : X ⟶ Y) : Planar Q X Y
  | coupon {X Y} (q : Q X Y) : Planar Q X Y
  | seq {X Y Z} (f : Planar Q X Y) (g : Planar Q Y Z) : Planar Q X Z
  | tensor {X Y U V} (f : Planar Q X Y) (g : Planar Q U V) : Planar Q (X ⊗ U) (Y ⊗ V)
  | cup (X) : Planar Q (𝟙_ (Word ι)) (X ⊗ Word.reverse X)
  | cap (X) : Planar Q (Word.reverse X ⊗ X) (𝟙_ (Word ι))

namespace Planar
set_option backward.isDefEq.respectTransparency false

variable {Q : Word ι → Word ι → Type v} {R : Word ι → Word ι → Type w}
  {S : Word ι → Word ι → Type s} {X Y Z U V : Word ι}

/-- The straight diagram `X → X`. -/
abbrev id (X : Word ι) : Planar Q X X := .wire (𝟙 X)

/-- Whisker on the left with a straight block `U`. -/
abbrev left (U : Word ι) (f : Planar Q X Y) := (id U).tensor f

/-- Whisker on the right with a straight block `U`. -/
abbrev right (f : Planar Q X Y) (U : Word ι) := f.tensor (id U)

/-- Rebracket by a change of parentheses that preserves the leaf sequence. -/
def reassoc (h : TensorWord.leaves X = TensorWord.leaves Y) : Planar Q X Y :=
  .wire (TensorWord.rebracket h).hom

/-- Bend the coupon or whole subdiagram `f` into a map `Y⁺ → X⁺`. -/
def mate (f : Planar Q X Y) : Planar Q (Word.reverse Y) (Word.reverse X) :=
  .seq (.wire (ρ_ _).inv) <| .seq (left _ (.cup X)) <|
    .seq (left _ (f.right _)) <| .seq (.wire (α_ _ _ _).inv) <|
    .seq ((cap Y).right _) (.wire (λ_ _).hom)

/-- Replace every coupon `q : Q X Y` by a diagram with exactly those ports. -/
def subst (σ : ∀ {A B}, Q A B → Planar R A B) :
    ∀ {A B}, Planar Q A B → Planar R A B
  | _, _, .wire h => .wire h
  | _, _, .coupon q => σ q
  | _, _, .seq f g => .seq (subst σ f) (subst σ g)
  | _, _, .tensor f g => .tensor (subst σ f) (subst σ g)
  | _, _, .cup A => .cup A
  | _, _, .cap A => .cap A

@[simp] theorem subst_coupon (f : Planar Q X Y) : f.subst (R := Q) (fun q => .coupon q) = f := by
  induction f <;> simp_all [subst]

/-- Substitutions compose by substitution into each replacement `σ q`. -/
theorem subst_subst (σ : ∀ {A B}, Q A B → Planar R A B)
    (τ : ∀ {A B}, R A B → Planar S A B) (f : Planar Q X Y) :
    (f.subst σ).subst τ = f.subst (fun q => (σ q).subst τ) := by
  induction f <;> simp_all [subst]

variable {C : Type t} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C)
local notation "E" => Word.eval F

/-- A coupon assignment interprets each `q : Q X Y` by an arrow `⟦X⟧ ⟶ ⟦Y⟧`. -/
abbrev Assignment (Q : Word ι → Word ι → Type v) :=
  ∀ {A B : Word ι}, Q A B → (E A ⟶ E B)

variable (a : Assignment F Q)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a diagram in a pivotal target. Juxtaposition acts by `⊗ₘ`. -/
def eval : ∀ {A B}, Planar Q A B → (E A ⟶ E B)
  | _, _, .wire h => (Word.evaluation F).map h
  | _, _, .coupon q => a q
  | _, _, .seq f g => eval f ≫ eval g
  | _, _, .tensor f g => eval f ⊗ₘ eval g
  | _, _, .cup A => Word.cup F p A
  | _, _, .cap A => Word.cap F p A

@[simp] theorem eval_id (X : Word ι) : eval F p a (id X) = 𝟙 (E X) := rfl

@[simp] theorem eval_seq (f : Planar Q X Y) (g : Planar Q Y Z) :
    eval F p a (f.seq g) = eval F p a f ≫ eval F p a g := rfl

@[simp] theorem eval_left (U : Word ι) (f : Planar Q X Y) :
    eval F p a (left U f) = E U ◁ eval F p a f :=
  id_tensorHom _ _

@[simp] theorem eval_right (f : Planar Q X Y) (U : Word ι) :
    eval F p a (f.right U) = eval F p a f ▷ E U :=
  tensorHom_id _ _

/-- Interchange inside any two adjacent blocks of arbitrary arity. -/
theorem eval_interchange {W : Word ι} (f : Planar Q X Y) (g : Planar Q U V)
    (h : Planar Q Y Z) (i : Planar Q V W) :
    eval F p a ((f.tensor g).seq (h.tensor i)) =
      eval F p a ((f.seq h).tensor (g.seq i)) :=
  tensorHom_comp_tensorHom (eval F p a f) (eval F p a g) (eval F p a h) (eval F p a i)

/-- The graphical bend computes the categorical mate under the word pairing. -/
theorem eval_mate (f : Planar Q X Y) :
    eval F p a f.mate = Word.mate F p (eval F p a f) := by
  unfold mate
  simp only [eval_seq, eval_left, eval_right]
  rfl

/-- Substitution evaluates by changing the coupon assignment, even when
a replacement occurs under cups or caps inside a larger diagram. -/
theorem eval_subst (σ : ∀ {A B}, R A B → Planar Q A B) (f : Planar R X Y) :
    eval F p a (f.subst σ) = eval F p (fun q => eval F p a (σ q)) f := by
  induction f <;> simp_all only [subst, eval]

/-- Equal-valued local replacements preserve evaluation in every surrounding
diagram, with any number of occurrences of a given coupon. -/
theorem eval_subst_congr (σ τ : ∀ {A B}, R A B → Planar Q A B)
    (h : ∀ {A B} (q : R A B), eval F p a (σ q) = eval F p a (τ q))
    (f : Planar R X Y) : eval F p a (f.subst σ) = eval F p a (f.subst τ) := by
  rw [eval_subst, eval_subst]
  have e : (fun {A B} (q : R A B) => eval F p a (σ q)) =
      (fun {A B} (q : R A B) => eval F p a (τ q)) := by
    funext A B q
    exact h q
  rw [e]

end Planar
end CatLib.TQFT
