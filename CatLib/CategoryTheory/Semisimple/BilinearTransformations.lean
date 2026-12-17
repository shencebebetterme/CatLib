/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:24:36 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # Bilinear functors on split semisimple categories

If C and D are split semisimple, a transformation of k-bilinear functors out of
C × D is determined independently on each ordered pair of simple representatives.
This allows tensorators to be constructed from their values on simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] (k : Type*) [Field k] [Linear k C] [Linear k D] [Linear k E]
  (splitC : IsSplit k C) (ssC : ∀ X : C, IsFiniteSemisimple X)
  (splitD : IsSplit k D) (ssD : ∀ Y : D, IsFiniteSemisimple Y)
  (F G : C ⥤ D ⥤ E) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, (F.obj X).Additive] [∀ X, (G.obj X).Additive]
  [∀ X, (F.obj X).Linear k] [∀ X, (G.obj X).Linear k]

/-- Evaluation gives Nat(F,G) ≃ₗ ∏ᵢⱼ Hom(F(Sᵢ,Tⱼ), G(Sᵢ,Tⱼ)). -/
def bilinearComponents :
    (F ⟶ G) ≃ₗ[k] (∀ (i : SimpleClass C) (j : SimpleClass D),
      (F.obj i.rep).obj j.rep ⟶ (G.obj i.rep).obj j.rep) :=
  (componentsLinearEquiv k splitC ssC F G).trans (LinearEquiv.piCongrRight fun i =>
    componentsLinearEquiv k splitD ssD (F.obj i.rep) (G.obj i.rep))

/-- Chosen isomorphisms F(Sᵢ,Tⱼ) ≅ G(Sᵢ,Tⱼ) extend to all pairs of objects. -/
def bilinearIso (v : ∀ (i : SimpleClass C) (j : SimpleClass D),
    (F.obj i.rep).obj j.rep ≅ (G.obj i.rep).obj j.rep) : F ≅ G where
  hom := (bilinearComponents k splitC ssC splitD ssD F G).symm fun i j => (v i j).hom
  inv := (bilinearComponents k splitC ssC splitD ssD G F).symm fun i j => (v i j).inv
  hom_inv_id := by
    apply (bilinearComponents k splitC ssC splitD ssD F F).injective
    funext i j
    change (bilinearComponents k splitC ssC splitD ssD F G
        ((bilinearComponents k splitC ssC splitD ssD F G).symm _)) i j ≫
      (bilinearComponents k splitC ssC splitD ssD G F
        ((bilinearComponents k splitC ssC splitD ssD G F).symm _)) i j = 𝟙 _
    simp
  inv_hom_id := by
    apply (bilinearComponents k splitC ssC splitD ssD G G).injective
    funext i j
    change (bilinearComponents k splitC ssC splitD ssD G F
        ((bilinearComponents k splitC ssC splitD ssD G F).symm _)) i j ≫
      (bilinearComponents k splitC ssC splitD ssD F G
        ((bilinearComponents k splitC ssC splitD ssD F G).symm _)) i j = 𝟙 _
    simp

/-- The extension evaluates to the prescribed isomorphism on each simple pair. -/
@[simp] theorem bilinearIso_hom_app (v : ∀ (i : SimpleClass C) (j : SimpleClass D),
    (F.obj i.rep).obj j.rep ≅ (G.obj i.rep).obj j.rep) (i : SimpleClass C) (j : SimpleClass D) :
    ((bilinearIso k splitC ssC splitD ssD F G v).hom.app i.rep).app j.rep = (v i j).hom :=
  congrFun (congrFun ((bilinearComponents k splitC ssC splitD ssD F G).apply_symm_apply _) i) j

end CatLib.Semisimple
