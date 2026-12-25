/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:29:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Extension


/-! # The extension recovers the original model on generators
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {I : Type u} {r : I → Relation X} (H : X ⥤ E) [H.Additive] [H.Linear k]
  (h : Respects r H) [HasFiniteColimits E]

/-- The universal Hom bijection on a free model. -/
def generatorHom (A : X) (Z : E) :
    ((extend k H h).obj ((gen k r).obj A) ⟶ Z) ≃ (H.obj A ⟶ Z) :=
  ((universal k H h).equiv _ _).trans (freeEquiv k H h A Z).toEquiv

theorem generatorHom_right {A : X} {Z W : E}
    (a : (extend k H h).obj ((gen k r).obj A) ⟶ Z) (f : Z ⟶ W) :
    generatorHom k H h A W (a ≫ f) = generatorHom k H h A Z a ≫ f := by
  change freeEquiv k H h A W ((pairing k H h).app _ W (a ≫ f)) = _
  rw [(pairing k H h).right]
  exact freeEquiv_right k H h _ f

theorem generatorHom_left {A B : X} (f : A ⟶ B) {Z : E}
    (a : (extend k H h).obj ((gen k r).obj B) ⟶ Z) :
    generatorHom k H h A Z ((gen k r ⋙ extend k H h).map f ≫ a) =
      H.map f ≫ generatorHom k H h B Z a := by
  change freeEquiv k H h A Z
    ((pairing k H h).app _ Z ((extend k H h).map ((gen k r).map f) ≫ a)) = _
  rw [(pairing k H h).left]
  exact freeEquiv_left k H h f _

def recoverObj (A : X) : (gen k r ⋙ extend k H h).obj A ≅ H.obj A where
  hom := (generatorHom k H h A _).symm (𝟙 _)
  inv := generatorHom k H h A _ (𝟙 _)
  hom_inv_id := by
    apply (generatorHom k H h A _).injective
    rw [generatorHom_right,Equiv.apply_symm_apply,id_comp]
    rfl
  inv_hom_id := by
    rw [← generatorHom_right,id_comp,Equiv.apply_symm_apply]

/-- Naturality for all maps in the input category. -/
def recover : gen k r ⋙ extend k H h ≅ H :=
  NatIso.ofComponents (recoverObj k H h) (by
    intro A B f
    apply (generatorHom k H h A _).injective
    rw [generatorHom_left,generatorHom_right]
    dsimp only [recoverObj]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,id_comp,comp_id])

end CatLib.Kelly.Sketch
