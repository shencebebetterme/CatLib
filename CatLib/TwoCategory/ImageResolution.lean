/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:12 +08:00
-/
module

public import CatLib.TwoCategory.Comparison

/-! # Transporting a resolution into the essential image

A resolution of `𝟙 X` by composites through `G` gives a resolution of
any module functor out of `Comparison.obj G k X`. Each resulting term
comes from the original bicategory, since the comparison on arrows
out of `G` is an equivalence. No prior fullness of the comparison on
arrows out of `X` is required.

This is the summand step of the reconstruction argument. Compare
Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.4.
-/

@[expose] public section
namespace CatLib.TwoCategory.Comparison
open CategoryTheory Bicategory

/-- An additive functor `T` carries a finite resolution of `P` to one
of any object `Q` with `u : T.obj P ≅ Q`. -/
theorem map_resolution {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Additive]
    {I : Type*} [Fintype I] {P : C} {V : I → C} {Q : D} (u : T.obj P ≅ Q)
    (i : ∀ j, P ⟶ V j) (r : ∀ j, V j ⟶ P) (total : ∑ j, i j ≫ r j = 𝟙 P) :
    ∑ j, (u.inv ≫ T.map (i j)) ≫ T.map (r j) ≫ u.hom = 𝟙 Q := by
  calc
    _ = u.inv ≫ T.map (∑ j, i j ≫ r j) ≫ u.hom := by
      rw [T.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [T.map_comp, Category.assoc, Category.assoc]
    _ = _ := by rw [total, T.map_id, Category.id_comp, u.inv_hom_id]

variable {B : Type*} [Bicategory B] (G : B) (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] {X Y : B}

/-- Write `H` for the comparison. A composite `H(a ≫ b) ≫ F` with
`b : G ⟶ X` lies in its essential image. Represent `H(b) ≫ F` by
some `c : G ⟶ Y`, then use `a ≫ c` as the preimage. -/
theorem comp_mem_essImage (a : X ⟶ G) (b : G ⟶ X) (F : obj G k X ⟶ obj G k Y) :
    (onHom G k X Y).essImage ((onHom G k X X).obj (a ≫ b) ≫ F) := by
  let := onHom_from_base_isEquivalence G k Y
  let H := onHom G k G Y
  let t := (onHom G k G X).obj b ≫ F
  refine ⟨a ≫ H.objPreimage t, ⟨?_⟩⟩
  exact compIso G k a (H.objPreimage t) ≪≫
    ((onHom G k X G).obj a ◁ᵢ H.objObjPreimageIso t) ≪≫
    (α_ ((onHom G k X G).obj a) ((onHom G k G X).obj b) F).symm ≪≫
    ((compIso G k a b).symm ▷ᵢ F)

/-- If `∑ j, i j ≫ r j = 𝟙 (𝟙 X)` through `a j ≫ b j`, every module
functor `F` from the comparison object at `X` has a resolution
`∑ j, s j ≫ t j = 𝟙 F` through objects of the essential image. -/
theorem imageResolution {n : ℕ} (a : Fin n → (X ⟶ G)) (b : Fin n → (G ⟶ X))
    (i : ∀ j, 𝟙 X ⟶ a j ≫ b j) (r : ∀ j, a j ≫ b j ⟶ 𝟙 X)
    (total : ∑ j, i j ≫ r j = 𝟙 (𝟙 X)) (F : obj G k X ⟶ obj G k Y) :
    ∃ (V : Fin n → (obj G k X ⟶ obj G k Y)) (s : ∀ j, F ⟶ V j) (t : ∀ j, V j ⟶ F),
      (∑ j, s j ≫ t j) = 𝟙 F ∧ ∀ j, (onHom G k X Y).essImage (V j) := by
  let T := onHom G k X X ⋙ postcomp (obj G k X) F
  let u : T.obj (𝟙 X) ≅ F := (unitIso G k X ▷ᵢ F) ≪≫ λ_ F
  exact ⟨fun j => T.obj (a j ≫ b j),
    fun j => u.inv ≫ T.map (i j), fun j => T.map (r j) ≫ u.hom,
    map_resolution T u i r total, fun j => comp_mem_essImage G k (a j) (b j) F⟩

end CatLib.TwoCategory.Comparison
