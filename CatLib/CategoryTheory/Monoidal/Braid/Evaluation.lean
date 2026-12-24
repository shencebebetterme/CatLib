/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:43:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Concatenation

/-! # The monoidal functor evaluating a braid on tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)

/-- On arrows, this is precisely the existing action of the presented group. -/
def evaluate : Braid ⥤ C where
  obj A := power X A.size
  map {A B} f := by
    cases f with
    | of a => exact (act X a).hom
  map_id A := congrArg Iso.hom (act_one X A.size)
  map_comp f g := by
    cases f with | of a =>
    cases g with | of b =>
    exact congrArg Iso.hom (act_mul X b a)

theorem evaluate_of (A : Braid) (g : GroupOn A.size) :
    (evaluate X).map (Hom.of A g) = (act X g).hom := rfl

theorem evaluate_generator (n : ℕ) (i : Fin (n-1)) :
    (evaluate X).map (Hom.of ⟨n⟩ (generator n i)) =
      (ArtinBraid.crossing X (𝟙_ C) n i.val).hom :=
  congrArg Iso.hom (act_generator X i)

/-- Canonical tensor structure on braid evaluation. -/
def evaluateCore : (evaluate X).CoreMonoidal where
  εIso := Iso.refl _
  μIso A B := concat X A.size B.size
  μIso_hom_natural_left {A B} f Y := by
    cases f with
    | of a =>
      change (act X a).hom ▷ power X Y.size ≫ _ = _ ≫ (act X (juxtapose a (1 : GroupOn Y.size))).hom
      rw [juxtapose, map_one, mul_one]
      exact concat_action_left X a _
  μIso_hom_natural_right {A B} Y f := by
    cases f with
    | of b =>
      change power X Y.size ◁ (act X b).hom ≫ _ = _ ≫ (act X (juxtapose (1 : GroupOn Y.size) b)).hom
      rw [juxtapose, map_one, one_mul]
      exact concat_action_right X _ b
  associativity A B D := by
    rw [show (α_ A B D).hom = eqToHom (Braid.ext (Nat.add_assoc _ _ _)) from rfl, eqToHom_map]
    exact concat_assoc X A.size B.size D.size
  left_unitality A := by
    rw [show (λ_ A).hom = eqToHom (Braid.ext (Nat.zero_add _)) from rfl, eqToHom_map,
      Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact (concat_unit X A.size).symm
  right_unitality A := by
    erw [show (ρ_ A).hom = 𝟙 A from rfl, (evaluate X).map_id, Iso.refl_hom, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    rfl

instance evaluateMonoidal : (evaluate X).Monoidal := (evaluateCore X).toMonoidal

/-- Evaluation sends a single strand to the chosen object up to the left unitor. -/
def evaluateStrand : (evaluate X).obj strand ≅ X := λ_ X

end CatLib.Braid
