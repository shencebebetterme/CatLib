import CatLib.TQFT.Bends

/-! # Signed words and the two paths around the pentagon -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT
open CatLib.TQFT.Word

variable {ι : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : ι → C) (p : PivotalStructure C)
    (a b c d : ι)

example : reverse (FreeMonoidalCategory.of (.up a : Strand ι) ⊗
    FreeMonoidalCategory.of (.down b : Strand ι)) =
    FreeMonoidalCategory.of (.up b : Strand ι) ⊗ FreeMonoidalCategory.of (.down a : Strand ι) :=
  rfl

example : eval F (TensorWord.bracket [.up a, .down b]) = F a ⊗ ((F b)ᘁ ⊗ 𝟙_ C) := rfl

example (X Y Z T : Word ι) :
    (evaluation F).map ((α_ (X ⊗ Y) Z T).hom ≫ (α_ X Y (Z ⊗ T)).hom) =
    (evaluation F).map ((α_ X Y Z).hom ▷ T ≫ (α_ X (Y ⊗ Z) T).hom ≫
      X ◁ (α_ Y Z T).hom) := by
  have h : TensorWord.leaves (((X ⊗ Y) ⊗ Z) ⊗ T) =
      TensorWord.leaves (X ⊗ (Y ⊗ (Z ⊗ T))) := by simp
  exact (TensorWord.map_eq_compare (label F) _ h).trans
    (TensorWord.map_eq_compare (label F) _ h).symm

example (X Y : Word ι) (f : eval F X ⟶ eval F Y) :
    mate F p (mate F p f) ≫ eqToHom (congrArg (eval F) (reverse_reverse Y)) =
      eqToHom (congrArg (eval F) (reverse_reverse X)) ≫ f :=
  mate_mate F p f

#print axioms TensorWord.nonempty_hom_iff
#print axioms TensorWord.compare_trans
#print axioms TensorWord.append_assoc
#print axioms TensorWord.append_nil
#print axioms TensorWord.nil_append
#print axioms PivotalStructure.turn_turn
#print axioms PivotalStructure.turn_tensor
#print axioms Word.leaves_reverse
#print axioms Word.reversal_reverse
#print axioms Word.snake
#print axioms Word.snake_reverse
#print axioms Word.slide_cup
#print axioms Word.slide_cap
#print axioms Word.mate_comp
#print axioms Word.mate_eq
#print axioms Word.mate_mate
