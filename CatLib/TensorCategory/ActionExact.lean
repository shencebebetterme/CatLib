/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Acting on a fixed object is exact in the acting object, when the acting category is rigid.
-/
public import CatLib.TensorCategory.ActionAdjunction
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Opposite

@[expose] public section
/-! # The action of a rigid category is exact in the acting variable -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite

universe v₁ u₁ v₂ u₂

section Mate

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The right dual `fᘁ : Yᘁ ⟶ Xᘁ` of a morphism `f : X ⟶ Y` is an epimorphism as soon as
tensoring `f` on the right with any object gives a monomorphism: morphisms `Xᘁ ⟶ Z`
correspond to morphisms `𝟙 ⟶ X ⊗ Z`, and composing with `fᘁ` corresponds to composing with
`f ▷ Z`. -/
theorem epi_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y)
    (hf : ∀ Z : C, Mono (f ▷ Z)) : Epi (fᘁ) := by
  refine ⟨fun {Z} h h' e => ?_⟩
  have key : ∀ g : Xᘁ ⟶ Z, η_ Y Yᘁ ≫ Y ◁ (fᘁ ≫ g) = (η_ X Xᘁ ≫ X ◁ g) ≫ f ▷ Z := by
    intro g
    rw [MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
      Category.assoc, whisker_exchange]
  have h1 : (η_ X Xᘁ ≫ X ◁ h) ≫ f ▷ Z = (η_ X Xᘁ ≫ X ◁ h') ≫ f ▷ Z := by
    rw [← key h, ← key h', e]
  have := hf Z
  have h2 := congrArg (tensorLeftHomEquiv _ X Xᘁ _).symm ((cancel_mono (f ▷ Z)).mp h1)
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h2
  exact (cancel_epi (ρ_ Xᘁ).hom).mp h2

end Mate

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Under the adjunctions between acting by an object and acting by its right dual, composing
a morphism `g : n ⟶ X ⊙ₗ m` with `f ⊵ₗ m` corresponds to composing its transpose
`Xᘁ ⊙ₗ n ⟶ m` with `fᘁ ⊵ₗ n`. -/
theorem rightAdjointMate_actionHomLeft_comp_transpose {X Y : C} [HasRightDual X]
    [HasRightDual Y] (f : X ⟶ Y) {n m : M} (g : n ⟶ X ⊙ₗ m) :
    fᘁ ⊵ₗ n ≫ Xᘁ ⊴ₗ g ≫ (αₗ Xᘁ X m).inv ≫ ε_ X Xᘁ ⊵ₗ m ≫ (λₗ m).hom =
      Yᘁ ⊴ₗ (g ≫ f ⊵ₗ m) ≫ (αₗ Yᘁ Y m).inv ≫ ε_ Y Yᘁ ⊵ₗ m ≫ (λₗ m).hom := by
  have h1 : fᘁ ⊵ₗ (X ⊙ₗ m) ≫ (αₗ Xᘁ X m).inv = (αₗ Yᘁ X m).inv ≫ (fᘁ ▷ X) ⊵ₗ m := by
    rw [whiskerRight_actionHomLeft]
    simp
  have h2 : Yᘁ ⊴ₗ (f ⊵ₗ m) ≫ (αₗ Yᘁ Y m).inv = (αₗ Yᘁ X m).inv ≫ (Yᘁ ◁ f) ⊵ₗ m := by
    rw [whiskerLeft_actionHomLeft]
    simp
  have h3 : (fᘁ ▷ X) ⊵ₗ m ≫ ε_ X Xᘁ ⊵ₗ m = (Yᘁ ◁ f) ⊵ₗ m ≫ ε_ Y Yᘁ ⊵ₗ m := by
    rw [← comp_actionHomLeft, ← comp_actionHomLeft, rightAdjointMate_comp_evaluation]
  rw [← action_exchange_assoc, reassoc_of% h1, reassoc_of% h3, actionHomRight_comp,
    Category.assoc, reassoc_of% h2]

/-- Acting with `f : X ⟶ Y` on an object of `M` gives a monomorphism as soon as acting with
the right dual `fᘁ` on every object of `M` gives an epimorphism. -/
theorem mono_actionHomLeft_of_epi_rightAdjointMate {X Y : C} [HasRightDual X]
    [HasRightDual Y] (f : X ⟶ Y) (hf : ∀ n : M, Epi (fᘁ ⊵ₗ n)) (m : M) :
    Mono (f ⊵ₗ m) := by
  refine ⟨fun {n} g g' e => ?_⟩
  have h1 := rightAdjointMate_actionHomLeft_comp_transpose f g
  have h2 := rightAdjointMate_actionHomLeft_comp_transpose f g'
  rw [e, ← h2] at h1
  have := hf n
  have h3 := (cancel_epi (fᘁ ⊵ₗ n)).mp h1
  let adj := actionLeftAdjunction M X Xᘁ
  have h4 : (adj.homEquiv n m).symm (show n ⟶ (actionLeft M X).obj m from g) =
      (adj.homEquiv n m).symm (show n ⟶ (actionLeft M X).obj m from g') := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h3
  exact (adj.homEquiv n m).symm.injective h4

end Action

section Opposite

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- An exact pairing in `D` is an exact pairing in the monoidal opposite, with the two
objects exchanged. -/
@[instance_reducible]
def exactPairingMop (X Y : D) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := by
    apply Quiver.Hom.unmop_inj
    simp
  evaluation_coevaluation' := by
    apply Quiver.Hom.unmop_inj
    simp

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]

open scoped MonoidalRightAction

end Opposite

section Abelian

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B]

/-- An additive functor between abelian categories that preserves finite colimits and
monomorphisms preserves finite limits. -/
theorem preservesFiniteLimits_of_preservesMonomorphisms
    (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hB : ∃ a : Abelian B, a.toPreadditive = ‹Preadditive B›) (F : A ⥤ B) [F.Additive]
    [PreservesFiniteColimits F] [F.PreservesMonomorphisms] : PreservesFiniteLimits F := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have h1 := ((Functor.preservesFiniteColimits_tfae F).out 4 1).mp ‹PreservesFiniteColimits F›
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
    fun S hS => ⟨(h1 S hS).1, ?_⟩
  have := hS.mono_f
  infer_instance

end Abelian

end CatLib.TensorCategory
