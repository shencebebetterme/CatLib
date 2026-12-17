/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:04:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.DeligneFactorization
public import CatLib.TensorCategory.DeligneTensorLift

/-! # The two canonical central embeddings and their Deligne extension

The half-braidings give a separately right exact bilinear functor whenever
the original category is multitensor. Restriction of its Deligne extension
to either exterior inclusion recovers the corresponding central embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C]

/-- The positive and negative central embeddings, followed by tensor product,
are separately right exact and linear for every braided multitensor category. -/
def centralPairBilinear : RightExactBilinearFunctor k C C (Center C) := by
  let B := MultiringCategory.tensorBilinear k C
  refine ⟨pairFunctor C, ?_, ?_⟩
  · intro Y
    let F := Prod.sectL C Y ⋙ pairFunctor C
    let : PreservesFiniteColimits (Prod.sectL C Y ⋙ B.obj) := (B.property.1 Y).1
    let : PreservesFiniteColimits (F ⋙ Center.forget C) := by
      apply preservesFiniteColimits_of_natIso (F := Prod.sectL C Y ⋙ B.obj)
      exact NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves F (Center.forget C), ?_⟩
    exact ⟨fun {X Z f} r => Center.ext _ _ (by change (r • f) ⊗ₘ 𝟙 Y = r • (f ⊗ₘ 𝟙 Y); simp)⟩
  · intro X
    let F := Prod.sectR X C ⋙ pairFunctor C
    let : PreservesFiniteColimits (Prod.sectR X C ⋙ B.obj) := (B.property.2 X).1
    let : PreservesFiniteColimits (F ⋙ Center.forget C) := by
      apply preservesFiniteColimits_of_natIso (F := Prod.sectR X C ⋙ B.obj)
      exact NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp; rfl)
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves F (Center.forget C), ?_⟩
    exact ⟨fun {Y Z f} r => Center.ext _ _ (by change 𝟙 X ⊗ₘ (r • f) = r • (𝟙 X ⊗ₘ f); simp)⟩

variable {P : Type*} [Category* P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max u v} k C C P)

/-- The canonical right exact linear functor of (8.18). -/
abbrev centerLift := (T.lift (centralPairBilinear k C)).obj

/-- Its restriction to the positive exterior inclusion is the usual central lift. -/
def centerLiftPositive : (Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj) ⋙ centerLift k C T ≅ Center.ofBraided C :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (T.liftIso (centralPairBilinear k C)) ≪≫
    NatIso.ofComponents (fun X => whiskerLeftIso ((Center.ofBraided C).obj X)
      (εIso (reverseBraided (A := C))).symm ≪≫ ρ_ _) (by
        intro X Y f
        apply Center.ext
        change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (Y ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = ((X ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom) ≫ f
        simp)

/-- Its restriction to the negative exterior inclusion is the reverse central lift. -/
def centerLiftNegative : (Prod.sectR (𝟙_ C) C ⋙ T.tensor.obj) ⋙ centerLift k C T ≅ reverseBraided (A := C) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (T.liftIso (centralPairBilinear k C)) ≪≫
    NatIso.ofComponents (fun Y => whiskerRightIso (εIso (Center.ofBraided C)).symm
      ((reverseBraided (A := C)).obj Y) ≪≫ λ_ _) (by
        intro X Y f
        apply Center.ext
        change (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (𝟙 (𝟙_ C) ▷ Y) ≫ (λ_ Y).hom = ((𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom) ≫ f
        simp)

end CatLib.FusionCenter
