module

public import CatLib.TQFT.PlanarRelations
public import CatLib.TQFT.BendTensor

/-!
# Local relations for nested bends

A cup for `X ⊗ Y` is drawn by inserting the `Y`-cup in the `X`-cup.
A cap for the same boundary removes the `X`-cap first. These local
replacements, together with bending and sliding rules, are stated on
syntax and hold for every pivotal interpretation.

See EGNO, *Tensor Categories*, §§2.10 and 4.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.Planar
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {ι : Type u} {Q : Word ι → Word ι → Type v} {P : Word ι → Word ι → Type w}
  {X Y : Word ι}
local notation "I" => 𝟙_ (Word ι)

/-- Insert the second cup between the two legs `X` and `X⁺` of the first. -/
def nestedCup (X Y : Word ι) : Planar Q I ((X ⊗ Y) ⊗ (Word.reverse Y ⊗ Word.reverse X)) :=
  .seq (.cup X) <| .seq ((wire (ρ_ X).inv).right _) <|
    .seq ((left X (.cup Y)).right _) <|
      .seq ((wire (α_ X Y (Word.reverse Y)).inv).right _) (.wire (α_ _ _ _).hom)

/-- Evaluate the inner pair `X⁺ ⊗ X` before the outer pair `Y⁺ ⊗ Y`. -/
def nestedCap (X Y : Word ι) : Planar Q ((Word.reverse Y ⊗ Word.reverse X) ⊗ (X ⊗ Y)) I :=
  .seq (.wire (α_ _ _ _).hom) <| .seq (left _ (.wire (α_ _ _ _).inv)) <|
    .seq (left _ ((cap X).right Y)) <| .seq (left _ (.wire (λ_ Y).hom)) (.cap Y)

/-- Relations for bends, including the order reversal `(f ⊗ g)⁺ = g⁺ ⊗ f⁺`.
All terms on both sides are diagrams on the same words. -/
inductive BendMove : {X Y : Word ι} → Planar Q X Y → Planar Q X Y → Prop where
  | cupUnit : BendMove (cup I) (wire (ρ_ I).inv)
  | capUnit : BendMove (cap I) (wire (ρ_ I).hom)
  | cupTensor (X Y : Word ι) : BendMove (cup (X ⊗ Y)) (nestedCup X Y)
  | capTensor (X Y : Word ι) : BendMove (cap (X ⊗ Y)) (nestedCap X Y)
  | mateCup (X : Word ι) : BendMove (cup X).mate (cap (Word.reverse X))
  | mateCap (X : Word ι) : BendMove (cap X).mate (cup (Word.reverse X))
  | mateTensor {X Y U V : Word ι} (f : Planar Q X Y) (g : Planar Q U V) :
      BendMove (f.tensor g).mate (g.mate.tensor f.mate)
  | slideCup {X Y : Word ι} (f : Planar Q X Y) :
      BendMove ((cup Y).seq (left Y f.mate)) ((cup X).seq (f.right (Word.reverse X)))
  | slideCap {X Y : Word ι} (f : Planar Q X Y) :
      BendMove ((f.mate.right X).seq (cap X)) ((left (Word.reverse Y) f).seq (cap Y))

/-- Substitution takes a local move to the same move on the substituted diagrams. -/
theorem BendMove.subst (σ : ∀ {A B}, Q A B → Planar P A B) {f g : Planar Q X Y}
    (h : BendMove f g) : BendMove (f.subst σ) (g.subst σ) := by
  cases h with
  | cupUnit => exact .cupUnit
  | capUnit => exact .capUnit
  | cupTensor X Y => exact .cupTensor X Y
  | capTensor X Y => exact .capTensor X Y
  | mateCup X => exact .mateCup X
  | mateCap X => exact .mateCap X
  | mateTensor f g => exact .mateTensor (f.subst σ) (g.subst σ)
  | slideCup f => exact .slideCup (f.subst σ)
  | slideCap f => exact .slideCap (f.subst σ)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (a : Assignment F Q)
local notation "E" => Word.eval F

/-- The nested diagram computes the chosen cup of `X ⊗ Y`. -/
theorem eval_nestedCup (X Y : Word ι) :
    eval F p a (nestedCup X Y) = Word.cup F p (X ⊗ Y) := by
  unfold nestedCup
  simp only [eval_seq, eval_right, eval_left]
  rw [Word.cup_tensor]
  change Word.cup F p X ≫ (ρ_ (E X)).inv ▷ E (Word.reverse X) ≫
    (E X ◁ Word.cup F p Y) ▷ E (Word.reverse X) ≫
    (α_ (E X) (E Y) (E (Word.reverse Y))).inv ▷ E (Word.reverse X) ≫ (α_ _ _ _).hom = _
  monoidal

/-- The nested diagram computes the chosen cap of `X ⊗ Y`. -/
theorem eval_nestedCap (X Y : Word ι) :
    eval F p a (nestedCap X Y) = Word.cap F p (X ⊗ Y) := by
  unfold nestedCap
  simp only [eval_seq, eval_left, eval_right]
  rw [Word.cap_tensor]
  change (α_ (E (Word.reverse Y)) (E (Word.reverse X)) (E X ⊗ E Y)).hom ≫
    E (Word.reverse Y) ◁ (α_ (E (Word.reverse X)) (E X) (E Y)).inv ≫
    E (Word.reverse Y) ◁ (Word.cap F p X ▷ E Y) ≫ E (Word.reverse Y) ◁ (λ_ (E Y)).hom ≫
    Word.cap F p Y = _
  monoidal

/-- Every bend move has equal evaluations `⟦f⟧ = ⟦g⟧` in a pivotal target. -/
theorem BendMove.sound {f g : Planar Q X Y} (h : BendMove f g) :
    eval F p a f = eval F p a g := by
  cases h with
  | cupUnit => exact Word.cup_unit F p
  | capUnit => exact Word.cap_unit F p
  | cupTensor X Y => exact (eval_nestedCup F p a X Y).symm
  | capTensor X Y => exact (eval_nestedCap F p a X Y).symm
  | mateCup X =>
    rw [eval_mate]
    exact Word.mate_cup F p X
  | mateCap X =>
    rw [eval_mate]
    exact Word.mate_cap F p X
  | mateTensor f g =>
    rw [eval_mate]
    simp only [eval, eval_mate]
    exact Word.mate_tensor F p (eval F p a f) (eval F p a g)
  | slideCup f =>
    rw [eval_seq, eval_left, eval_mate, eval_seq, eval_right]
    exact Word.slide_cup F p (eval F p a f)
  | slideCap f =>
    rw [eval_seq, eval_right, eval_mate, eval_seq, eval_left]
    exact Word.slide_cap F p (eval F p a f)

end CatLib.TQFT.Planar
