module

public import CatLib.TQFT.Presented

/-!
# The evaluation functor of a planar presentation

Giving values for the coupons compatible with the additional relations
produces a strong monoidal functor. Its unit and tensor comparisons are
identities because the boundary words remember their full parentheses.
This is the presentation form of the diagram calculus of Joyal and Street,
*The geometry of tensor calculus I*.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.Presented
open Planar
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*} (R : Rules Q)
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : ι → C) (p : PivotalStructure C) (a : Assignment F Q)
    (h : ∀ {X Y} {f g : Planar Q X Y}, R f g → eval F p a f = eval F p a g)

/-- Descend the assignment to a functor `Presented R ⥤ C`. -/
def evaluate : Presented R ⥤ C where
  obj X := Word.eval F X.word
  map := Quotient.lift (eval F p a) (fun _ _ r => Related.sound F p a h r)
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

local notation "G" => evaluate R F p a h

@[simp] theorem evaluate_map {X Y : Word ι} (f : Planar Q X Y) :
    (G).map (ofDiagram R f) = eval F p a f := rfl

/-- Evaluation commutes with the tensor product on the quotient,
`G(f ⊗ₘ g) = G(f) ⊗ₘ G(g)`. -/
theorem evaluate_tensor {X Y U V : Presented R} (f : X ⟶ Y) (g : U ⟶ V) :
    (G).map (f ⊗ₘ g) = (G).map f ⊗ₘ (G).map g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- A bent morphism evaluates to the mate of the interpreted diagram
under the pairing of the two boundary words. -/
theorem evaluate_mate {X Y : Presented R} (f : X ⟶ Y) :
    (G).map (fᘁ) = Word.mate F p (X := X.word) (Y := Y.word) ((G).map f) := by
  induction f using Quotient.inductionOn with
  | _ f => exact eval_mate F p a f

instance evaluateMonoidal : (G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by
      rintro X Y ⟨f⟩ Z
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact (eval_right F p a f Z.word).symm
    μIso_hom_natural_right := by
      rintro X Y Z ⟨f⟩
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact (eval_left F p a Z.word f).symm
    associativity := by
      intro X Y Z
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intro X
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := by
      intro X
      simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      rfl }

/-- The value on a cup is the transported coevaluation `𝟙 ⟶ ⟦X⟧ ⊗ ⟦X⁺⟧`. -/
theorem evaluate_cup (X : Presented R) :
    (G).map (η_ X (Xᘁ)) = Word.cup F p X.word := rfl

/-- The value on a cap is the transported evaluation `⟦X⁺⟧ ⊗ ⟦X⟧ ⟶ 𝟙`. -/
theorem evaluate_cap (X : Presented R) :
    (G).map (ε_ X (Xᘁ)) = Word.cap F p X.word := rfl

end CatLib.TQFT.Presented
