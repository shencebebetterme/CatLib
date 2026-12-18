/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:40:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal

/-! # Tensoring a universal family on the right -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

namespace Universal
variable {A B : D ⥤ C} (p : Universal A B) (Y : C) {N : C}

def tensorPart : Family (A ⋙ tensorRight Y) B (p.obj ⊗ Y) where
  app M := p.part.app M ▷ Y ≫ (α_ (B.obj M) p.obj Y).hom
  naturality M L f := by
    change A.map f ▷ Y ≫ _ ≫ _ = (_ ≫ _) ≫ B.map f ▷ _
    rw [← comp_whiskerRight_assoc,p.part.natural,comp_whiskerRight,assoc,
      associator_naturality_left,assoc]

variable [HasRightDual Y]

def curry (q : Family (A ⋙ tensorRight Y) B N) : Family A B (N ⊗ Yᘁ) where
  app M := tensorRightHomEquiv _ Y (Yᘁ) _ (q.app M) ≫ (α_ (B.obj M) N (Yᘁ)).hom
  naturality M L f := by
    have e : A.map f ▷ Y ≫ q.app L = q.app M ≫ B.map f ▷ N := q.naturality _
    have n := (tensorRightAdjunction Y (Yᘁ)).homEquiv_naturality_left (A.map f) (q.app L)
    simp only [tensorRightAdjunction,Adjunction.mkOfHomEquiv_homEquiv] at n
    change _ ≫ _ ≫ _ = (_ ≫ _) ≫ B.map f ▷ _
    erw [← assoc,← n,e,tensorRightHomEquiv_naturality,assoc,
      associator_naturality_left]
    rw [assoc]

theorem curry_injective : Function.Injective (curry (A := A) (B := B) Y (N := N)) := by
  intro q r e
  ext M
  apply (tensorRightHomEquiv _ Y (Yᘁ) _).injective
  apply (cancel_mono (α_ (B.obj M) N (Yᘁ)).hom).mp
  exact congrArg (fun z : Family A B (N ⊗ Yᘁ) => z.app M) e

theorem curry_post (f : p.obj ⊗ Y ⟶ N) :
    curry Y ((p.tensorPart Y).post f) = p.part.post (tensorRightHomEquiv _ Y (Yᘁ) _ f) := by
  ext M
  change tensorRightHomEquiv _ Y (Yᘁ) _ ((_ ▷ Y ≫ _) ≫ _) ≫ _ = _
  have h (g : (B.obj M ⊗ p.obj) ⊗ Y ⟶ B.obj M ⊗ N) :
      tensorRightHomEquiv _ Y (Yᘁ) _ (p.part.app M ▷ Y ≫ g) =
        p.part.app M ≫ tensorRightHomEquiv _ Y (Yᘁ) _ g := by
    apply (tensorRightHomEquiv _ Y (Yᘁ) _).symm.injective
    rw [Equiv.symm_apply_apply,tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply]
  erw [Family.post_app,assoc (p.part.app M ▷ Y),h,assoc (p.part.app M)]
  congr 1
  dsimp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
  monoidal

def tensor : Universal (A ⋙ tensorRight Y) B where
  obj := p.obj ⊗ Y
  part := p.tensorPart Y
  bij Z := by
    constructor
    · intro f g h
      apply (tensorRightHomEquiv _ Y (Yᘁ) _).injective
      apply (p.bij _).injective
      rw [← p.curry_post,← p.curry_post,h]
    · intro q
      refine ⟨(tensorRightHomEquiv _ Y (Yᘁ) _).symm (p.desc (curry Y q)),?_⟩
      apply curry_injective
      rw [p.curry_post,Equiv.apply_symm_apply]
      exact (p.equiv _).apply_symm_apply _

end Universal
end CatLib.HopfDouble
