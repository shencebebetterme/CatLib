/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:25:52 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Crossing
public import CatLib.FusionCategory.Fibonacci.SimpleComponents
public import CatLib.FusionCategory.Dimension.Subcategory

/-! # Extending the crossing to a Fibonacci subcategory

Use semisimplicity to extend the unit and generator components. The two
channel inclusions in the generator square test the remaining hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory RelativeHalfBraiding ClosedSimpleClasses
open Category Limits
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {S : ClosedSimpleClasses ℂ C} {X : C}

/-- Read the splitting in the ambient category. -/
def Split.underlying {A : S.Category} (P : Split A) : Split A.obj where
  cup := P.cup.hom
  cap := P.cap.hom
  tr := P.tr.hom
  mul := P.mul.hom
  cup_cap := congrArg S.property.ι.map P.cup_cap
  tr_mul := congrArg S.property.ι.map P.tr_mul
  cup_mul := congrArg S.property.ι.map P.cup_mul
  tr_cap := congrArg S.property.ι.map P.tr_cap
  total := congrArg S.property.ι.map P.total

namespace Numbering
variable (N : Numbering S.Category)
local notation "A" => SimpleClass.rep (N.label 1)
local notation "L" => S.property.ι ⋙ tensorLeft X
local notation "R" => S.property.ι ⋙ tensorRight X

omit [Fintype (SimpleClass C)] in
private theorem tensor_natural (e : L ≅ R) {U V Y Z : S.Category} (f : U ⟶ Y) (g : V ⟶ Z)
    (h : e.app (U ⊗ V) = crossTests (e.app U) (e.app V)) :
    X ◁ (f.hom ⊗ₘ g.hom) ≫ (e.app (Y ⊗ Z)).hom =
      X ◁ (f.hom ⊗ₘ g.hom) ≫ (crossTests (e.app Y) (e.app Z)).hom := by
  have t : CrossingSquare (e.app (U ⊗ V)) (e.app (Y ⊗ Z)) (f.hom ⊗ₘ g.hom) :=
    e.hom.naturality (f ⊗ₘ g)
  rw [h] at t
  have a : CrossingSquare (e.app U) (e.app Y) f.hom := e.hom.naturality f
  have b : CrossingSquare (e.app V) (e.app Z) g.hom := e.hom.naturality g
  exact Eq.trans t (Eq.symm (a.tensor b))

include N in
private theorem tensor_all (e : L ≅ R)
    (u : e.app (𝟙_ S.Category) = (ρ_ X ≪≫ (λ_ X).symm))
    (t : e.app (A ⊗ A) = crossTests (e.app A) (e.app A)) (Y Z : S.Category) :
    e.app (Y ⊗ Z) = crossTests (e.app Y) (e.app Z) := by
  have left (U : S.Category) :
      e.app ((𝟙_ S.Category) ⊗ U) = crossTests (e.app (𝟙_ S.Category)) (e.app U) := by
    have h : CrossingSquare (e.app ((𝟙_ S.Category) ⊗ U)) (e.app U) (λ_ U.obj).hom :=
      e.hom.naturality (λ_ U).hom
    rw [u]
    exact CrossingSquare.unique (e := (λ_ U.obj).symm) h.symm (CrossingSquare.left_unit (e.app U)).symm
  have right : e.app (A ⊗ (𝟙_ S.Category)) =
      crossTests (e.app A) (e.app (𝟙_ S.Category)) := by
    have h : CrossingSquare (e.app (A ⊗ (𝟙_ S.Category))) (e.app A) (ρ_ (A).obj).hom :=
      e.hom.naturality (ρ_ A).hom
    rw [u]
    exact CrossingSquare.unique (e := (ρ_ (A).obj).symm) h.symm (CrossingSquare.right_unit (e.app A)).symm
  have gen : e.app (A ⊗ Z) = crossTests (e.app A) (e.app Z) := by
    apply Iso.ext
    apply N.test (tensorLeft A ⋙ L) (X := Z)
    · intro f
      have k := tensor_natural e (𝟙 A) f right
      rw [show (𝟙 A : A ⟶ A).hom ⊗ₘ f.hom = (A).obj ◁ f.hom from id_tensorHom _ _] at k
      exact k
    · intro f
      have k := tensor_natural e (𝟙 A) f t
      rw [show (𝟙 A : A ⟶ A).hom ⊗ₘ f.hom = (A).obj ◁ f.hom from id_tensorHom _ _] at k
      exact k
  apply Iso.ext
  apply N.test (tensorRight Z ⋙ L) (X := Y)
  · intro f
    have k := tensor_natural e f (𝟙 Z) (left Z)
    rw [show f.hom ⊗ₘ (𝟙 Z : Z ⟶ Z).hom = f.hom ▷ Z.obj from tensorHom_id _ _] at k
    exact k
  · intro f
    have k := tensor_natural e f (𝟙 Z) gen
    rw [show f.hom ⊗ₘ (𝟙 Z : Z ⟶ Z).hom = f.hom ▷ Z.obj from tensorHom_id _ _] at k
    exact k

private theorem channels (P : Split A) (e : L ≅ R)
    (u : e.app (𝟙_ S.Category) = (ρ_ X ≪≫ (λ_ X).symm))
    (h : CrossingSquare (e.app A) (crossTests (e.app A) (e.app A)) P.tr.hom) :
    e.app (A ⊗ A) = crossTests (e.app A) (e.app A) := by
  let := S.simple_underlying A
  have d : fusionFPDim ℂ (A).obj = φ := (S.fpDim_obj _).symm.trans N.generatorFPDim
  have a := P.underlying.cross_cup (e.app A) d h
  have n₁ : CrossingSquare (e.app (𝟙_ S.Category)) (e.app (A ⊗ A)) P.cup.hom :=
    e.hom.naturality P.cup
  have n₂ : CrossingSquare (e.app A) (e.app (A ⊗ A)) P.tr.hom := e.hom.naturality P.tr
  rw [u] at n₁
  have cup := Eq.trans n₁ (Eq.symm a)
  have tr := Eq.trans n₂ (Eq.symm h)
  apply Iso.ext
  have total : X ◁ (P.cap.hom ≫ P.cup.hom + P.mul.hom ≫ P.tr.hom) = 𝟙 _ :=
    (congrArg (fun q => X ◁ q) P.underlying.total).trans (whiskerLeft_id _ _)
  have lhs := congrArg (· ≫ (e.app (A ⊗ A)).hom) total
  have rhs := congrArg (· ≫ (crossTests (e.app A) (e.app A)).hom) total
  rw [id_comp] at lhs rhs
  refine lhs.symm.trans (Eq.trans ?_ rhs)
  simp only [MonoidalPreadditive.whiskerLeft_add,whiskerLeft_comp,Preadditive.add_comp,assoc,cup,tr]
  rfl

/-- Promote the crossing on the generator to a relative half-braiding. -/
theorem extend_crossing (P : Split A) (s : X ⊗ (A).obj ≅ (A).obj ⊗ X)
    (h : CrossingSquare s (crossTests s s) P.tr.hom) :
    ∃ b : RelativeHalfBraiding S.property.ι X, b.β A = s := by
  obtain ⟨e,u,v⟩ := N.extendIso (L) (R) (ρ_ X ≪≫ (λ_ X).symm) s
  have c := N.channels P e u (by rw [v]; exact h)
  refine ⟨{ β := e.app
            naturality := fun f => e.hom.naturality f
            monoidal := ?_ },v⟩
  intro U V
  change X ◁ 𝟙 (U.obj ⊗ V.obj) ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 (U.obj ⊗ V.obj) ▷ X
  rw [N.tensor_all e u c]
  simp [crossTests]

omit [Fintype (SimpleClass C)] in
private theorem unit_cross (a : RelativeHalfBraiding S.property.ι X) :
    a.β (𝟙_ S.Category) = (ρ_ X ≪≫ (λ_ X).symm) :=
  CrossingSquare.unique (e := Iso.refl _) a.cross_ε (CrossingSquare.refl _)

/-- Testing a morphism of relative centers only needs the generator. -/
theorem natural_of_generator {Y : C} (a : RelativeHalfBraiding S.property.ι X)
    (b : RelativeHalfBraiding S.property.ι Y) (f : X ⟶ Y)
    (h : f ▷ (A).obj ≫ (b.β A).hom = (a.β A).hom ≫ (A).obj ◁ f) (Z : S.Category) :
    f ▷ Z.obj ≫ (b.β Z).hom = (a.β Z).hom ≫ Z.obj ◁ f := by
  have step (U : S.Category) (g : U ⟶ Z)
      (t : f ▷ U.obj ≫ (b.β U).hom = (a.β U).hom ≫ U.obj ◁ f) :
      X ◁ g.hom ≫ f ▷ Z.obj ≫ (b.β Z).hom =
        X ◁ g.hom ≫ (a.β Z).hom ≫ Z.obj ◁ f := by
    have n₁ : X ◁ g.hom ≫ (a.β Z).hom = (a.β U).hom ≫ g.hom ▷ X := a.naturality g
    have n₂ : Y ◁ g.hom ≫ (b.β Z).hom = (b.β U).hom ≫ g.hom ▷ Y := b.naturality g
    rw [whisker_exchange_assoc,n₂,← assoc,t,assoc,whisker_exchange,← assoc _ (a.β Z).hom,n₁,assoc]
  apply N.test (L) (X := Z)
  · intro g
    apply step _ g
    rw [unit_cross a,unit_cross b]
    change f ▷ (𝟙_ C) ≫ _ = _ ≫ (𝟙_ C) ◁ f
    simp
  · exact fun g => step _ g h

theorem crossing_ext (a b : RelativeHalfBraiding S.property.ι X) (h : a.β A = b.β A)
    (Z : S.Category) : a.β Z = b.β Z := by
  apply Iso.ext
  simpa using (N.natural_of_generator b a (𝟙 X) (by simp [h]) Z)

end Numbering
end CatLib.Fibonacci
