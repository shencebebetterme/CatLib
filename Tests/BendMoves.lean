import CatLib.TQFT.BendMoves

/-! # Checking the local bend moves before and after coupon substitution -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT CatLib.TQFT.Planar

variable {ι : Type*} {Q : Word ι → Word ι → Type*} {P : Word ι → Word ι → Type*}
  {X Y U V : Word ι}

example : BendMove (Q := Q) (cup (𝟙_ (Word ι))) (wire (ρ_ _).inv) :=
  .cupUnit

example : BendMove (Q := Q) (cap (𝟙_ (Word ι))) (wire (ρ_ _).hom) :=
  .capUnit

example (X Y : Word ι) : BendMove (Q := Q) (cup (X ⊗ Y)) (nestedCup X Y) :=
  .cupTensor X Y

example (X Y : Word ι) : BendMove (Q := Q) (cap (X ⊗ Y)) (nestedCap X Y) :=
  .capTensor X Y

example (f : Planar Q X Y) (g : Planar Q U V) :
    Related BendMove (f.tensor g).mate (g.mate.tensor f.mate) :=
  .extra (.mateTensor f g)

example (σ : ∀ {A B}, Q A B → Planar P A B) (q : Q X Y) :
    BendMove (((cup Y).seq (left Y (coupon q).mate)).subst σ)
      (((cup X).seq ((coupon q).right (Word.reverse X))).subst σ) :=
  BendMove.subst σ (.slideCup (coupon q))

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (a : Assignment F Q)

-- Insert the local move inside an unrelated context and apply soundness.
example (f : Planar Q U V) (X Y : Word ι) :
    eval F p a (f.tensor (cap (X ⊗ Y))) = eval F p a (f.tensor (nestedCap X Y)) :=
  Related.sound F p a (R := BendMove) (BendMove.sound F p a)
    (.tensor (.refl f) (.extra (.capTensor X Y)))

example {f g : Planar Q X Y} (h : Related BendMove f g) :
    eval F p a f = eval F p a g :=
  Related.sound F p a (R := BendMove) (BendMove.sound F p a) h

#print axioms eval_nestedCup
#print axioms eval_nestedCap
#print axioms BendMove.subst
#print axioms BendMove.sound
