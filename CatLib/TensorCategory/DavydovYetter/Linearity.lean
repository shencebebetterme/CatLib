/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:59:41 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Read
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Linear comparison of the Davydov–Yetter and bar cochains
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable [Preadditive D] [MonoidalPreadditive D]
variable {P P' R R' Q W : D} {n : ℕ}

theorem prepend_add (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (s t : Family F n P R Q) :
    prepend W a b (s + t) = prepend W a b s + prepend W a b t := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    simp [prepend, Preadditive.comp_add, Preadditive.add_comp]
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ _ ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ _)
      (atHead s w.1) (atHead t w.1)) w.2

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

theorem prepend_smul (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (s : Family F n P R Q) (r : k) :
    prepend W a b (r • s) = r • prepend W a b s := by
  induction n generalizing P P' R R' with
  | zero =>
    funext w
    simp [prepend]
  | succ n ih =>
    funext w
    exact congrFun (ih (a ▷ _ ≫ (α_ W P _).hom) ((α_ W R _).inv ≫ b ▷ _)
      (atHead s w.1)) w.2

variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)

variable (n : ℕ) (A B : RelativeCenter F)

/-- Bar cochains become exactly the natural families with the
prescribed endpoints. -/
def comparison :
    (source p n A ⟶ B) ≃ₗ[k] cochains F n A.1 (𝟙_ D) B.1 k :=
  LinearEquiv.ofBijective ({
    toFun := fun f => ⟨read p n A B f, read_natural p n A B f⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      change read p n A B (f + g) = read p n A B f + read p n A B g
      induction n generalizing A with
      | zero =>
        funext w
        simp only [Pi.add_apply, read_zero]
        change p.unit A.1 ≫ (f.f + g.f) ≫ _ = _
        rw [Preadditive.add_comp, Preadditive.comp_add]
      | succ n ih =>
        rw [read_succ, read_succ, read_succ]
        erw [ih]
        funext w
        exact congrFun (prepend_add ((p A.1).part.app w.1) ((moveUnit F).hom.app w.1)
          (read p n ((comonad p).obj A) B f) (read p n ((comonad p).obj A) B g)) w.2
    map_smul' := by
      intro r f
      apply Subtype.ext
      change read p n A B (r • f) = r • read p n A B f
      induction n generalizing A with
      | zero =>
        funext w
        simp only [Pi.smul_apply, read_zero]
        change p.unit A.1 ≫ (r • f.f) ≫ _ = _
        rw [Linear.smul_comp, Linear.comp_smul]
      | succ n ih =>
        rw [read_succ, read_succ]
        erw [ih]
        funext w
        exact congrFun (prepend_smul k ((p A.1).part.app w.1) ((moveUnit F).hom.app w.1)
          (read p n ((comonad p).obj A) B f) r) w.2 } :
    (source p n A ⟶ B) →ₗ[k] cochains F n A.1 (𝟙_ D) B.1 k) ⟨by
      intro f g e
      exact read_injective p n A B (congrArg Subtype.val e), by
      intro t
      obtain ⟨f, e⟩ := read_surjective p n A B t.property
      exact ⟨f, Subtype.ext e⟩⟩

theorem comparison_apply (f : source p n A ⟶ B) :
    (comparison k p n A B f).val = read p n A B f := rfl

end CatLib.DavydovYetter.Bar
