/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:15:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Paired
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterProduct
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Relative
public import CatLib.CategoryTheory.Monoidal.Bimonad.Preferred

/-! # Pairing tests for the two sides of a universal crossing -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
variable [IsBimonad T]
open Functor.OplaxMonoidal IsBimonad
variable {X Y Z U V W : C}
open Bimonad
set_option maxHeartbeats 650000

theorem restrict_tensor (p : Pass T X X) (hp : TensorLaw X p) (M N : T.Algebra) :
    (restrict p).app (M ⊗ N) = vertical ((restrict p).app M) ((restrict p).app N) := by
  change p.app (M.A ⊗ N.A) ≫ (δ (F) M.A N.A ≫ (M.a ⊗ₘ N.a)) ▷ X =
    vertical (p.app M.A ≫ M.a ▷ X) (p.app N.A ≫ N.a ▷ X)
  rw [comp_whiskerRight,← assoc,(binary_iff (T := T) _).mpr hp,vertical_close]

theorem restrict_unit (p : Pass T X X) (hp : UnitLaw X p) :
    (restrict p).app (𝟙_ T.Algebra) = (ρ_ X).hom ≫ (λ_ X).inv := by
  apply (cancel_mono (λ_ X).hom).mp
  rw [assoc,Iso.inv_hom_id,comp_id]
  exact (assoc _ _ _).trans hp

theorem along (p : Pass T X X) (hp : UnitLaw X p) (ht : TensorLaw X p)
    (M N : T.Algebra) [ExactPairing M.A N.A] (h : Compatible (F) M.a N.a) :
    Along (A := M.A) (B := N.A) ((restrict p).app M) ((restrict p).app N) where
  cap := by
    rw [← restrict_tensor p ht,← restrict_unit p hp]
    exact ((restrict p).naturality (show N ⊗ M ⟶ 𝟙_ T.Algebra from ⟨ε_ M.A N.A,h.ev.trans (assoc _ _ _).symm⟩)).symm
  cup := by
    rw [← restrict_tensor p ht,← assoc,← restrict_unit p hp]
    exact (restrict p).naturality (show 𝟙_ T.Algebra ⟶ M ⊗ N from ⟨η_ M.A N.A,h.coev⟩)

omit [IsBimonad T] in
theorem restrict_stack (p : Pass T X U) (q : Pass T Y V) (A : C) :
    (restrict (stack p q)).app (T.free.obj A) =
      horizontal ((restrict p).app (T.free.obj A)) ((restrict q).app (T.free.obj A)) := by
  have e : (p.app (T.obj (T.obj A)) ≫ (μ₀) (T.obj A) ▷ U) ≫ (μ₀) A ▷ U =
      X ◁ (μ₀) A ≫ p.app (T.obj A) ≫ (μ₀) A ▷ U := by
    have t : X ◁ (μ₀) A ≫ p.app (T.obj A) =
        p.app (T.obj (T.obj A)) ≫ T.map ((μ₀) A) ▷ U := p.naturality _
    rw [assoc,← assoc (X ◁ _),t,assoc,← comp_whiskerRight,← comp_whiskerRight,T.assoc]
  change (stack p q).app (T.obj A) ≫ (μ₀) A ▷ _ = _
  rw [stack_horizontal,horizontal_slide _ _ _ _ _ e]
  rfl

omit [IsBimonad T] in
theorem pre_free (p : Pass T X Y) (A : C) :
    X ◁ (η₀) A ≫ (restrict p).app (T.free.obj A) = p.app A :=
  congrArg (fun z : Pass T X Y => z.app A) ((freeEquivalence T X Y).symm_apply_apply p)

omit [IsBimonad T] in
theorem restrict_empty (A : C) : (restrict (emptyPass T)).app (T.free.obj A) =
    (λ_ (T.obj A)).hom ≫ (ρ_ (T.obj A)).inv := by
  change ((λ_ _).hom ≫ (η₀) (T.obj A) ≫ (ρ_ _).inv) ≫ (μ₀) A ▷ _ = _
  rw [assoc,assoc,← rightUnitor_inv_naturality,← assoc ((η₀) _),T.left_unit,id_comp]
  rfl

omit [IsBimonad T] in
theorem pass_comm (p : Pass T X X) (q : Pass T Y Y) (f : X ⟶ Y)
    (h : ∀ A, f ▷ T.obj A ≫ (restrict q).app (T.free.obj A) =
      (restrict p).app (T.free.obj A) ≫ T.obj A ◁ f) (A : C) :
    f ▷ A ≫ q.app A = p.app A ≫ T.obj A ◁ f := by
  rw [← pre_free p,← pre_free q,assoc,← whisker_exchange_assoc,h]

variable (P : Centralizer T.toFunctor) [RightRigidCategory C]

theorem across_compatible [ExactPairing X Y]
    (a : (P X).obj ⟶ X) (b : (P Y).obj ⟶ Y)
    (h : ∀ A, Across ((restrict ((P X).part.post a)).app (T.free.obj A))
      ((restrict ((P Y).part.post b)).app (T.free.obj A))) :
    Compatible P.oplaxMonad.toFunctor a b where
  ev := by
    apply (P _).hom_ext
    intro A
    change _ ≫ _ ◁ (P.map _ ≫ P.counit) = _ ≫ _ ◁ (P.delta _ _ ≫ _)
    erw [whiskerLeft_comp,whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,
      P.counit_spec,P.delta_post_assoc]
    apply pass_comm (T := T)
    intro B
    rw [restrict_empty,restrict_stack]
    exact (h B).cap.symm
  coev := by
    apply (P _).hom_ext
    intro A
    change _ ≫ _ ◁ (P.map _ ≫ P.delta _ _ ≫ _) = _ ≫ _ ◁ (P.counit ≫ _)
    erw [whiskerLeft_comp,whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,
      P.counit_spec_assoc,P.delta_post]
    apply pass_comm (T := T)
    intro B
    rw [restrict_empty,restrict_stack,assoc]
    exact (h B).cup

end Centralizer
end CatLib.HopfDouble
