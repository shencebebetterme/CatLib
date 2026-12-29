/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:28:43 +08:00
-/
import CatLib.FusionCategory.Braid.Tower.Blocks

/-! # Endomorphism relations for the unbraided unit slide -/

open CategoryTheory MonoidalCategory CatLib CatLib.TensorLink
noncomputable section

example {C : Type*} [Category* C] [MonoidalCategory C] {Y : C}
    (u : Retract (𝟙_ C) Y) :
    UnitSlideCriteria u (unitSlide u) ∧
      ∃ W : Y ⊗ Y ⟶ Y ⊗ Y, unitSlide u ≫ W = (u.r ≫ u.i) ▷ Y ∧
        W ≫ unitSlide u = Y ◁ (u.r ≫ u.i) :=
  ⟨unitSlide_criteria u, unitSlide_inverse u⟩

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {Y S : C} [Simple S]
    (s : Retract S Y) (cover : Covers (S ⊗ S))

include s cover in
example (u : Retract (𝟙_ C) Y) (V : Y ⊗ Y ⟶ Y ⊗ Y) :
    UnitSlideCriteria u V ↔ V = unitSlide u :=
  ⟨fun h => h.unique k s cover, fun h => h.symm ▸ unitSlide_criteria u⟩

include s cover in
-- The projection determines the slide, independently of its chosen splitting.
example (u v : Retract (𝟙_ C) Y) (h : u.r ≫ u.i = v.r ≫ v.i) :
    unitSlide u = unitSlide v :=
  unitSlide_map k u v s cover id id id Function.surjective_id Function.surjective_id
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) h

section Reconstruction
variable {K : Type} [Field K] [IsAlgClosed K] {A B : Type*}
    [Category.{0} A] [FusionCategory K A] [Category.{0} B] [FusionCategory K B]
    {X : A} {Z : B}

-- No braiding on either category is required.
example (b : TensorBlocks K X Z) (l : Covers X) (r : Covers Z)
    {U : B} [Simple U] (i : Retract U Z) (h : Covers (U ⊗ U)) :
    ∃ F : A ≌ B, F.functor.Linear K ∧ Nonempty F.functor.Monoidal ∧
      Nonempty (F.functor.obj X ≅ Z) :=
  b.monoidal l r i h

example [BraidedCategory A] [BraidedCategory B] (b : Blocks K X Z)
    (l : Covers X) (r : Covers Z) :
    ∃ F : A ≌ B, F.functor.Linear K ∧ Nonempty F.functor.Braided ∧
      Nonempty (F.functor.obj X ≅ Z) :=
  b.braided_on l r

end Reconstruction
