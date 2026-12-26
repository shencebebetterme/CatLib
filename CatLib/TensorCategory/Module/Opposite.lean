/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Presentable.LocallyFinitelyPresentable
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.CategoryTheory.Presentable.Adjunction

@[expose] public section
universe w v u v₁ u₁

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.MonObj

namespace CategoryTheory

variable {k : Type w} [CommRing k]

section ModAdditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalLeftAction C D] [Preadditive D] {A : C} [MonObj A]

@[instance_reducible]
def Mod.preadditiveOfAdditiveAction
    (h : ∀ {X Y : D} (f g : X ⟶ Y), A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g) :
    Preadditive (Mod D A) where
  homGroup M N :=
    let L : (M.X ⟶ N.X) →+ (A ⊙ₗ M.X ⟶ A ⊙ₗ N.X) := AddMonoidHom.mk' (fun f => A ⊴ₗ f) h
    letI : Zero (M ⟶ N) := ⟨Mod.Hom.mk' 0 (by
      rw [Limits.comp_zero, Limits.zero_comp.symm]
      exact congrArg (· ≫ _) L.map_zero.symm)⟩
    letI : Add (M ⟶ N) := ⟨fun f g => Mod.Hom.mk' (f.hom + g.hom) (by
      rw [Preadditive.comp_add, h, Preadditive.add_comp, IsModHom.smul_hom, IsModHom.smul_hom])⟩
    letI : Neg (M ⟶ N) := ⟨fun f => Mod.Hom.mk' (-f.hom) (by
      rw [Preadditive.comp_neg, IsModHom.smul_hom, ← Preadditive.neg_comp]
      exact congrArg (· ≫ _) (L.map_neg f.hom).symm)⟩
    letI : Sub (M ⟶ N) := ⟨fun f g => Mod.Hom.mk' (f.hom - g.hom) (by
      rw [Preadditive.comp_sub, IsModHom.smul_hom, IsModHom.smul_hom, ← Preadditive.sub_comp]
      exact congrArg (· ≫ _) (L.map_sub f.hom g.hom).symm)⟩
    letI : SMul ℕ (M ⟶ N) := ⟨fun n f => Mod.Hom.mk' (n • f.hom) (by
      rw [Preadditive.comp_nsmul, IsModHom.smul_hom, ← Preadditive.nsmul_comp]
      exact congrArg (· ≫ _) (L.map_nsmul n f.hom).symm)⟩
    letI : SMul ℤ (M ⟶ N) := ⟨fun n f => Mod.Hom.mk' (n • f.hom) (by
      rw [Preadditive.comp_zsmul, IsModHom.smul_hom, ← Preadditive.zsmul_comp]
      exact congrArg (· ≫ _) (L.map_zsmul n f.hom).symm)⟩
    Function.Injective.addCommGroup Mod.Hom.hom (fun _ _ => Mod.Hom.ext) rfl (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Mod.Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Mod.Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The scalar multiples of module maps, when acting by `A` commutes with scalars. -/
@[instance_reducible]
def Mod.linearOfSMulAction (R : Type w) [Semiring R] [Linear R D]
    (hadd : ∀ {X Y : D} (f g : X ⟶ Y), A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g)
    (h : ∀ {X Y : D} (r : R) (f : X ⟶ Y), A ⊴ₗ (r • f) = r • A ⊴ₗ f) :
    letI := Mod.preadditiveOfAdditiveAction hadd
    Linear R (Mod D A) :=
  letI := Mod.preadditiveOfAdditiveAction hadd
  { homModule M N :=
      letI : SMul R (M ⟶ N) := ⟨fun r f => Mod.Hom.mk' (r • f.hom) (by
        rw [Linear.comp_smul, IsModHom.smul_hom, h, Linear.smul_comp])⟩
      Function.Injective.module R ⟨⟨Mod.Hom.hom, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => Mod.Hom.ext)
        (fun _ _ => rfl)
    smul_comp _ _ _ _ _ _ := Mod.Hom.ext (Linear.smul_comp _ _ _ _ _ _)
    comp_smul _ _ _ _ _ _ := Mod.Hom.ext (Linear.comp_smul _ _ _ _ _ _) }

end ModAdditive

section ModSelfAdditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (A : C) [MonObj A]

instance Mod.preadditive : Preadditive (Mod C A) :=
  Mod.preadditiveOfAdditiveAction (fun f g => MonoidalPreadditive.whiskerLeft_add f g)

instance Mod.linear (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    Linear R (Mod C A) :=
  Mod.linearOfSMulAction R (fun f g => MonoidalPreadditive.whiskerLeft_add f g)
    (fun r f => MonoidalLinear.whiskerLeft_smul _ r f)

end ModSelfAdditive

end CategoryTheory
