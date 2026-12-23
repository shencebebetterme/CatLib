/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:39:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import CatLib.TensorCategory.Module.BimoduleSubcategory

/-! # Lifting bimodule structures through fully faithful tensor functors -/

public section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] (ff : F.FullyFaithful) (A B : Mon C)

include ff in
/-- Every bimodule whose carrier lies in the strict image lifts with that carrier. -/
theorem lift_actions (X : C) (l : F.obj A.X ⊗ F.obj X ⟶ F.obj X)
    (r : F.obj X ⊗ F.obj B.X ⟶ F.obj X)
    (ul : (ε F ≫ F.map (MonObj.one (X := A.X))) ▷ _ ≫ l = (λ_ _).hom)
    (ur : _ ◁ (ε F ≫ F.map (MonObj.one (X := B.X))) ≫ r = (ρ_ _).hom)
    (al : (μ F _ _ ≫ F.map (MonObj.mul (X := A.X))) ▷ F.obj X ≫ l =
      (α_ _ _ _).hom ≫ F.obj A.X ◁ l ≫ l)
    (ar : F.obj X ◁ (μ F _ _ ≫ F.map (MonObj.mul (X := B.X))) ≫ r =
      (α_ _ _ _).inv ≫ r ▷ F.obj B.X ≫ r)
    (am : l ▷ F.obj B.X ≫ r = (α_ _ _ _).hom ≫ F.obj A.X ◁ r ≫ l) :
    ∃ P : Bimod A B, mapObj F P =
      (⟨F.obj X, l, ul, al, r, ur, ar, am⟩ : Bimod (F.mapMon.obj A) (F.mapMon.obj B)) := by
  let a := ff.preimage ((μIso F A.X X).inv ≫ l)
  let b := ff.preimage ((μIso F X B.X).inv ≫ r)
  have ha : μ F _ _ ≫ F.map a = l := by simp [a, ff.map_preimage]
  have hb : μ F _ _ ≫ F.map b = r := by simp [b, ff.map_preimage]
  revert ul ur al ar am
  rw [← ha, ← hb]
  intro ul ur al ar am
  refine ⟨⟨X, a, ?_, ?_, b, ?_, ?_, ?_⟩, rfl⟩
  · apply ff.map_injective
    apply (cancel_epi (μ F (𝟙_ C) X)).mp
    apply (cancel_epi (ε F ▷ F.obj X)).mp
    simpa [Functor.map_comp] using ul
  · apply ff.map_injective
    apply (cancel_epi (μ F (A.X ⊗ A.X) X)).mp
    apply (cancel_epi (μ F A.X A.X ▷ F.obj X)).mp
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, F.map_comp, Functor.LaxMonoidal.associativity_assoc] using al
  · apply ff.map_injective
    apply (cancel_epi (μ F X (𝟙_ C))).mp
    apply (cancel_epi (F.obj X ◁ ε F)).mp
    simpa [Functor.map_comp] using ur
  · apply ff.map_injective
    apply (cancel_epi (μ F X (B.X ⊗ B.X))).mp
    apply (cancel_epi (F.obj X ◁ μ F B.X B.X)).mp
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, F.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc] using ar
  · apply ff.map_injective
    apply (cancel_epi (μ F (A.X ⊗ X) B.X)).mp
    apply (cancel_epi (μ F A.X X ▷ F.obj B.X)).mp
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, F.map_comp, Functor.LaxMonoidal.associativity_assoc] using am

include ff in
theorem map_equivalence_of_surjective (surj : Function.Surjective F.obj) :
    (map F A B).IsEquivalence := by
  let := (mapFullyFaithful ff A B).full
  let := (mapFullyFaithful ff A B).faithful
  have : (map F A B).EssSurj := by
    constructor
    rintro ⟨Y,l,ul,al,r,ur,ar,am⟩
    obtain ⟨X,rfl⟩ := surj Y
    obtain ⟨P,e⟩ := lift_actions ff A B X l r ul ur al ar am
    exact ⟨P, ⟨eqToIso e⟩⟩
  exact {}

open Limits in
/-- Base change along a surjective-on-objects linear tensor equivalence,
with the target algebra identified by equality. Linearity is expressed on carriers. -/
theorem lift_equivalence {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Preadditive C] [Preadditive D]
    (k : Type*) [CommSemiring k] [Linear k C] [Linear k D]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k]
    (surj : Function.Surjective E.functor.obj) (A : Mon C) (B : Mon D)
    (e : E.functor.mapMon.obj A = B) :
    ∃ J : Bimod A A ≌ Bimod B B, Nonempty J.functor.Monoidal ∧
      ∀ {X Y : Bimod A A} (f g t : X ⟶ Y) (c : k), t.hom = c • f.hom + g.hom →
        (J.functor.map t).hom = c • (J.functor.map f).hom + (J.functor.map g).hom := by
  subst B
  let F := Bimodule.map E.functor A A
  let : F.IsEquivalence := Bimodule.map_equivalence_of_surjective E.fullyFaithfulFunctor A A surj
  refine ⟨F.asEquivalence, ⟨Bimodule.mapMonoidal E.functor A⟩, ?_⟩
  intro X Y f g t c ht
  change E.functor.map t.hom = c • E.functor.map f.hom + E.functor.map g.hom
  rw [ht, E.functor.map_add, E.functor.map_smul]

end CatLib.Bimodule
