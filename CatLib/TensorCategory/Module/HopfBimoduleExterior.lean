/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:20:50 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Detecting projectivity on an exterior product (EGNO 7.18.9)

If P is nonzero, choose a functional on End(P) taking id to one.
Applying it to the first leg of a lift of id ⊠ f gives a lift of f.
Only the exterior Hom formula and preservation of epimorphisms in the
second variable are used.
-/

@[expose] public section
namespace CatLib.HopfBimodule

open CategoryTheory Limits
open scoped TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

/-- If a pure exterior product P ⊠ X is projective and P is nonzero,
then X is projective. The categories need not be finite or monoidal. -/
theorem projective_of_exterior (k : Type*) [Field k] {C D E : Type*}
    [Category* C] [Preadditive C] [Linear k C] [Category* D] [Preadditive D] [Linear k D]
    [Category* E] [Preadditive E] [Linear k E] (J : C × D ⥤ E)
    (hom : ∀ (P Q : C) (X Y : D),
      ((P ⟶ Q) ⊗[k] (X ⟶ Y)) ≃ₗ[k] (J.obj (P, X) ⟶ J.obj (Q, Y)))
    (hom_tmul : ∀ (P Q : C) (X Y : D) (f : P ⟶ Q) (g : X ⟶ Y),
      hom P Q X Y (f ⊗ₜ[k] g) = J.map (f ×ₘ g))
    (epi : ∀ (P : C) (X Y : D) (g : X ⟶ Y) [Epi g], Epi (J.map (𝟙 P ×ₘ g)))
    (P : C) (X : D) (hp : ¬ IsZero P) [Projective (J.obj (P, X))] : Projective X := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k
    (show 𝟙 P ≠ 0 from fun z => hp ((IsZero.iff_id_eq_zero P).mpr z))
  let extract (Y : D) := (TensorProduct.lid k (X ⟶ Y)).toLinearMap ∘ₗ
    φ.rTensor (X ⟶ Y) ∘ₗ (hom P P X Y).symm.toLinearMap
  have pure (Y : D) (a : P ⟶ P) (f : X ⟶ Y) :
      extract Y (J.map (a ×ₘ f)) = φ a • f := by
    rw [← hom_tmul]
    simp [extract]
  constructor
  intro Y Z f p ep
  have := epi P Y Z p
  obtain ⟨b, hb⟩ := Projective.factors (J.map (𝟙 P ×ₘ f)) (J.map (𝟙 P ×ₘ p))
  have post (a : J.obj (P, X) ⟶ J.obj (P, Y)) :
      extract Y a ≫ p = extract Z (a ≫ J.map (𝟙 P ×ₘ p)) := by
    obtain ⟨t, rfl⟩ := (hom P P X Y).surjective a
    induction t with
    | tmul g h =>
      rw [hom_tmul, pure, Linear.smul_comp, ← J.map_comp]
      change _ = extract Z (J.map ((g ≫ 𝟙 P) ×ₘ (h ≫ p)))
      rw [Category.comp_id, pure]
    | add a b ha hb => rw [map_add, map_add, Preadditive.add_comp, Preadditive.add_comp,
        map_add, ha, hb]
  exact ⟨extract Y b, by rw [post, hb, pure, hφ, one_smul]⟩

end CatLib.HopfBimodule
