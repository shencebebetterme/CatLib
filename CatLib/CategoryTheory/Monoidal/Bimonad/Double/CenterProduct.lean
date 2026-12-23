/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:09:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CentralizerBimonad

/-! # The strict tensor product on the center relative to a bimonad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C} (P : Centralizer T.toFunctor)
local notation "F" => T.toFunctor
local notation "Z₀" => fun X => Universal.obj (P X)
variable [IsBimonad T]

theorem unit_iff_close {X : C} (p : Pass T X X) : UnitLaw X p ↔ close p = 𝟙 _ := by
  unfold UnitLaw close
  rw [← cancel_epi (ρ_ X).hom]
  simp

namespace Object
variable {M N R S : Object T.toFunctor}

def isoMk (e : M.X ≅ N.X)
    (h : ∀ A, e.hom ▷ A ≫ N.p.app A = M.p.app A ≫ T.obj A ◁ e.hom) : M ≅ N where
  hom := ⟨e.hom,h⟩
  inv := ⟨e.inv,fun A => by
    apply (cancel_epi (e.hom ▷ A)).mp
    rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,id_comp,
      ← assoc,h,assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id]
    exact (comp_id _).symm⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

def product (M N : Object (F)) : Object (F) where
  X := M.X ⊗ N.X
  p := stack (T := T) M.p N.p
  unit := by
    apply (unit_iff_close (T := T) _).mpr
    rw [close_stack,(unit_iff_close (T := T) _).mp M.unit,
      (unit_iff_close (T := T) _).mp N.unit,tensorHom_id,id_whiskerRight]
  tensor := (binary_iff (T := T) _).mp
    (stack_binary ((binary_iff _).mpr M.tensor) ((binary_iff _).mpr N.tensor))

def productMap (f : M ⟶ N) (g : R ⟶ S) : product M R ⟶ product N S :=
  ⟨f.f ⊗ₘ g.f,stack_natural (T := T) _ _ _ _ f.comm g.comm⟩

variable (T)

def one : Object (F) :=
  ⟨𝟙_ C,emptyPass T,(unit_iff_close _).mpr close_empty,(binary_iff _).mp empty_binary⟩

instance tensorStruct : MonoidalCategoryStruct (Object (F)) where
  tensorObj := product
  tensorHom := productMap
  whiskerLeft M _ _ f := ⟨M.X ◁ f.f,by
    have h := (productMap (𝟙 M) f).comm
    change ∀ A, (𝟙 M.X ⊗ₘ f.f) ▷ A ≫ _ = _ ≫ _ ◁ (𝟙 M.X ⊗ₘ f.f) at h
    simpa only [id_tensorHom] using h⟩
  whiskerRight f M := ⟨f.f ▷ M.X,by
    have h := (productMap f (𝟙 M)).comm
    change ∀ A, (f.f ⊗ₘ 𝟙 M.X) ▷ A ≫ _ = _ ≫ _ ◁ (f.f ⊗ₘ 𝟙 M.X) at h
    simpa only [tensorHom_id] using h⟩
  tensorUnit := one T
  associator M N R := isoMk (α_ M.X N.X R.X) fun A =>
    (stack_assoc (T := T) M.p N.p R.p A).symm
  leftUnitor M := isoMk (λ_ M.X) fun A => (stack_left (T := T) M.p A).symm
  rightUnitor M := isoMk (ρ_ M.X) fun A => (stack_right (T := T) M.p A).symm

def inducing : Monoidal.InducingFunctorData (forget (F)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq M _ _ f := by change M.X ◁ f.f = 𝟙 _ ≫ M.X ◁ f.f ≫ 𝟙 _; simp
  whiskerRight_eq f M := by change f.f ▷ M.X = 𝟙 _ ≫ f.f ▷ M.X ≫ 𝟙 _; simp
  tensorHom_eq f g := by change f.f ⊗ₘ g.f = 𝟙 _ ≫ (f.f ⊗ₘ g.f) ≫ 𝟙 _; simp
  associator_eq M N R := by
    change (α_ M.X N.X R.X).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
      (α_ M.X N.X R.X).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  leftUnitor_eq M := by
    change (λ_ M.X).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ M.X).hom
    simp
  rightUnitor_eq M := by
    change (ρ_ M.X).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ M.X).hom
    simp

instance monoidal : MonoidalCategory (Object (F)) := Monoidal.induced _ (inducing T)
instance forgetMonoidal : (forget (F)).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ (inducing T)).toMonoidal

end Object
variable [RightRigidCategory C]
attribute [scoped instance] bimonad

def comparisonUnit : 𝟙_ (Object (F)) ≅ P.toCenter.obj (𝟙_ P.oplaxMonad.Algebra) :=
  Object.isoMk (Iso.refl _) fun A => by
    change 𝟙 _ ▷ A ≫ ((P (𝟙_ C)).part.post P.counit).app A =
      (emptyPass T).app A ≫ T.obj A ◁ 𝟙 _
    simp [P.post_counit]

def comparisonTensor (M N : P.oplaxMonad.Algebra) :
    P.toCenter.obj M ⊗ P.toCenter.obj N ≅ P.toCenter.obj (M ⊗ N) :=
  Object.isoMk (Iso.refl _) fun A => by
    change 𝟙 _ ▷ A ≫ ((P (M.A ⊗ N.A)).part.post
      (P.delta M.A N.A ≫ (M.a ⊗ₘ N.a))).app A =
        (stack (T := T) ((P M.A).part.post M.a) ((P N.A).part.post N.a)).app A ≫ T.obj A ◁ 𝟙 _
    rw [← Family.post_comp,P.post_delta,stack_post,id_whiskerRight,id_comp,whiskerLeft_id]
    exact (comp_id _).symm

instance comparisonMonoidal : P.toCenter.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := P.comparisonUnit
    μIso := P.comparisonTensor
    μIso_hom_natural_left := fun f Y => by
      apply Object.Hom.ext
      change f.f ▷ Y.A ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ Y.A
      simp
    μIso_hom_natural_right := fun X f => by
      apply Object.Hom.ext
      change X.A ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ X.A ◁ f.f
      simp
    associativity := fun X Y Z => by
      apply Object.Hom.ext
      change 𝟙 _ ▷ Z.A ≫ 𝟙 _ ≫ (α_ X.A Y.A Z.A).hom =
        (α_ X.A Y.A Z.A).hom ≫ X.A ◁ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := fun X => by
      apply Object.Hom.ext
      change (λ_ X.A).hom = 𝟙 _ ▷ X.A ≫ 𝟙 _ ≫ (λ_ X.A).hom
      simp
    right_unitality := fun X => by
      apply Object.Hom.ext
      change (ρ_ X.A).hom = X.A ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.A).hom
      simp }

open Functor.LaxMonoidal

theorem strict_unit : (ε P.toCenter).f = 𝟙 (𝟙_ C) := rfl
theorem strict_tensor (M N : P.oplaxMonad.Algebra) :
    (μ P.toCenter M N).f = 𝟙 (M.A ⊗ N.A) := rfl

end Centralizer
end CatLib.HopfDouble
