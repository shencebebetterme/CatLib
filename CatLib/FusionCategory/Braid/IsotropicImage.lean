/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:00:13 +08:00
-/
module

public import CatLib.FusionCategory.Braid.DistinctRows

/-! # The image of an isotropic set of monodromy blocks -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open BraidedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] {A I : Type*} [Fintype I] {Y W : C}

omit [IsAlgClosed k] in
theorem isotropic_image (u : W ⟶ Y) (v : Y ⟶ W) (uv : u ≫ v = 𝟙 _)
    (p : I → (Y ⟶ Y)) (sum : v ≫ u = ∑ i, p i)
    (iso : ∀ i j, (p i ⊗ₘ p j) ≫ (doubleBraiding Y Y).hom = p i ⊗ₘ p j) :
    Centralizes W W := by
  have r : u ≫ ∑ i, p i = u := by rw [← sum,← Category.assoc,uv,Category.id_comp]
  have eq : ((∑ i, p i) ⊗ₘ (∑ j, p j)) ≫ (doubleBraiding Y Y).hom =
      (∑ i, p i) ⊗ₘ (∑ j, p j) := by
    rw [CategoryTheory.sum_tensor]
    simp only [CategoryTheory.tensor_sum,Preadditive.sum_comp,iso]
  have fixed : (u ⊗ₘ u) ≫ (doubleBraiding Y Y).hom = u ⊗ₘ u := by
    have z := congrArg (fun f => (u ⊗ₘ u) ≫ f) eq
    simpa only [← Category.assoc,tensorHom_comp_tensorHom,r] using z
  have nat : (doubleBraiding W W).hom ≫ (u ⊗ₘ u) = u ⊗ₘ u := by
    change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ _ = _
    rw [Category.assoc,← braiding_naturality,← Category.assoc,← braiding_naturality,
      Category.assoc]
    exact fixed
  have z := congrArg (fun f => f ≫ (v ⊗ₘ v)) nat
  change (doubleBraiding W W).hom = 𝟙 _
  simpa only [Category.assoc,tensorHom_comp_tensorHom,uv,id_tensorHom_id,Category.comp_id] using z

theorem test_rows [CharZero k] (nd : IsMugerNondegenerate C)
    (p : A → (Y ⟶ Y)) (nz : ∀ a, p a ≠ 0)
    (b : A → A → kˣ) (sep : ∀ i j, (∀ l, b i l = b j l) → i = j)
    (e : ∀ i j, (p i ⊗ₘ p j) ≫ (doubleBraiding Y Y).hom = (b i j : k) • (p i ⊗ₘ p j))
    (a : I ↪ A) (u : W ⟶ Y) (v : Y ⟶ W)
    (fix : ∀ i, p (a i) ≫ v ≫ u = p (a i))
    (size : fusionGlobalFPDim (C := C) k ≤ (Fintype.card I : ℝ) ^ 2)
    (sym : Centralizes W W) (U V : C) (l : Centralizes U W) (r : Centralizes V W) :
    Centralizes U V := by
  obtain ⟨t,h⟩ := distinguish p nz b sep e
  refine centralizes_of_large_support k nd W sym (a.trans t) ?_ size U V l r
  intro i
  obtain ⟨f,nf⟩ := h (a i)
  refine ⟨f ≫ p (a i) ≫ v,fun z => nf ?_⟩
  have w := congrArg (fun g => g ≫ u) z
  simpa only [Category.assoc,fix,Limits.zero_comp] using w

end CatLib.DiagonalBraid
