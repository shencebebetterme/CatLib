/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkLeft
public import CatLib.FusionCategory.FusionChannels.FamilyRecognition
public import CatLib.FusionCategory.Frobenius.ActionTower

/-! # Strong monoidality from two commuting translations -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] {B X Y : C} {B' X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
    {q : F ⋙ tensorLeft B' ≅ tensorLeft B ⋙ F}

omit [IsAlgClosed k] in
/-- All arrows between two right translation factors lift if a generating left
translation commutes with both comparisons. -/
theorem Against.fullPair (p : P.Against q) (r : Q.Against q)
    (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (left : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level B n))) :
    P.FullPair Q := by
  intro f
  let g := (P.value e).hom ≫ F.map f ≫ (Q.value e).inv
  have sq (n : ℕ) : F.obj (ActionLink.level B n) ◁ g ≫ (Q.app _).hom =
      (P.app _).hom ≫ F.map (ActionLink.level B n ◁ f) := by
    induction n with
    | zero => exact at_unit e (by simp [g])
    | succ n ih => exact p.step r ih
  refine ⟨g,?_⟩
  intro A
  apply test_family (ActionLink.level B) left (F ⋙ tensorRight X')
  intro n a
  change F.map a ▷ X' ≫ _ = F.map a ▷ X' ≫ _
  rw [← whisker_exchange_assoc,Q.natural,reassoc_of% (sq n),
    P.natural_assoc,← F.map_comp,← F.map_comp,whisker_exchange]

/-- The two translations can be by different generators. -/
theorem Against.monoidal [F.Linear k] (p : P.Against q)
    (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (left : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level B n)))
    (right : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (tower X n))) :
    Nonempty F.Monoidal := by
  refine monoidal_of_spanned e P.power right (fun n m => ?_) (fun n m j => ?_)
  · exact (p.power m).fullPair (p.power n) e left
  · exact (p.power j).fullPair ((p.power n).mul (p.power m)) e left

end CatLib.TensorLink
