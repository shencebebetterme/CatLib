/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:30:38 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.EvenEquivalence

/-! # The projector onto the odd summand -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Compute the negative projector after applying a forgetful functor.
The splitting maps themselves are morphisms in the source category. -/
theorem odd_projection {C T : Type*} [Category* C] [Category* T]
    [FusionCategory ℂ C] [FusionCategory ℂ T] (U : T ⥤ C) [U.Additive]
    (t : 𝟭 C ⟶ 𝟭 C) {M B N : T} (e : M ≅ B ⊞ N)
    (pos : t.app (U.obj B) = 𝟙 _) (neg : t.app (U.obj N) = -𝟙 _) :
    ∃ (j : N ⟶ M) (q : M ⟶ N), j ≫ q = 𝟙 N ∧
      U.map (q ≫ j) = (2 : ℂ)⁻¹ • (𝟙 _ - t.app (U.obj M)) := by
  let j := biprod.inr ≫ e.inv
  let q := e.hom ≫ biprod.snd
  let i := biprod.inl ≫ e.inv
  let p := e.hom ≫ biprod.fst
  refine ⟨j,q,by simp [j,q],?_⟩
  have total : p ≫ i + q ≫ j = 𝟙 M := by
    simpa only [p,i,q,j,Category.assoc,Preadditive.comp_add,Preadditive.add_comp,
      Category.id_comp,Iso.hom_inv_id] using
      congrArg (fun f => e.hom ≫ f ≫ e.inv) (biprod.total (X := B) (Y := N))
  have sum : U.map (p ≫ i) + U.map (q ≫ j) = 𝟙 (U.obj M) := by
    rw [← U.map_add, total, U.map_id]
  have left : U.map i ≫ t.app (U.obj M) = U.map i :=
    (t.naturality (U.map i)).trans (by rw [pos,Category.id_comp]; rfl)
  have right : U.map j ≫ t.app (U.obj M) = -U.map j :=
    (t.naturality (U.map j)).trans (by rw [neg,Preadditive.neg_comp,Category.id_comp]; rfl)
  have dif : U.map (p ≫ i) - U.map (q ≫ j) = t.app (U.obj M) := by
    have s := congrArg (fun f => f ≫ t.app (U.obj M)) sum
    simp only [Preadditive.add_comp,Functor.map_comp,Category.assoc,left,right,
      Preadditive.comp_neg,Category.id_comp] at s
    simpa only [Functor.map_comp, sub_eq_add_neg] using s
  have eq (x y : U.obj M ⟶ U.obj M) : x + y - (x - y) = y + y := by abel
  erw [← sum, ← dif, eq, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end CatLib.ModularHeight
