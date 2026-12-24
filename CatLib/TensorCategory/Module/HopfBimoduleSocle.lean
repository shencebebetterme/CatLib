/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:21:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleExterior
public import CatLib.TensorCategory.ProjectiveSocle
public import CatLib.TensorCategory.Distinguished.Invertible

/-! # Comparing top and socle on an exterior product (EGNO 7.18.7)

An endomorphism of a projective cover acts by the same scalar on its
simple top and its simple socle. The assertion passes to exterior products
by linearity. This avoids any decomposition theorem for injectives of the
Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [FiniteTensorCategory k C]

include k in
/-- The action on a simple subobject and on a simple top is by one scalar. -/
theorem scalar_top_socle {P S X : C} [Simple S] [Simple X] {p : P ⟶ X}
    (hp : IsProjectiveCover p) (i : S ⟶ P) [Mono i] (a : P ⟶ P) :
    ∃ r : k, i ≫ a = r • i ∧ a ≫ p = r • p :=
  hp.scalar_top_socle_of_split k i (split_of_isAlgClosed C k S).surjective a

variable {E : Type w} [Category.{v} E] [Abelian E] [Linear k E]
    (J : C × C ⥤ E)
    (hom : ∀ P Q X Y : C, ((P ⟶ Q) ⊗[k] (X ⟶ Y)) ≃ₗ[k] (J.obj (P, X) ⟶ J.obj (Q, Y)))
    (hom_tmul : ∀ (P Q X Y : C) (f : P ⟶ Q) (g : X ⟶ Y),
      hom P Q X Y (f ⊗ₜ[k] g) = J.map (f ×ₘ g))

include hom_tmul in
/-- Exterior products of these two arrows transform by the same scalar
under every endomorphism of the ambient product object. -/
theorem scalar_top_socle_exterior {P Q S T X Y : C}
    [Simple S] [Simple T] [Simple X] [Simple Y] {p : P ⟶ X} {q : Q ⟶ Y}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    (i : S ⟶ P) (j : T ⟶ Q) [Mono i] [Mono j] (a : J.obj (P, Q) ⟶ J.obj (P, Q)) :
    ∃ r : k, J.map (i ×ₘ j) ≫ a = r • J.map (i ×ₘ j) ∧ a ≫ J.map (p ×ₘ q) = r • J.map (p ×ₘ q) := by
  obtain ⟨t, rfl⟩ := (hom P P Q Q).surjective a
  induction t with
  | add _ _ hx hy =>
    obtain ⟨r, hr, hr'⟩ := hx
    obtain ⟨s, hs, hs'⟩ := hy
    exact ⟨r + s, by simp only [map_add, Preadditive.comp_add, hr, hs, add_smul],
      by simp only [map_add, Preadditive.add_comp, hr', hs', add_smul]⟩
  | tmul a b =>
    obtain ⟨r, hr, hr'⟩ := scalar_top_socle k hp i a
    obtain ⟨s, hs, hs'⟩ := scalar_top_socle k hq j b
    rw [hom_tmul, ← J.map_comp, ← J.map_comp]
    change ∃ c : k, J.map ((i ≫ a) ×ₘ (j ≫ b)) = c • J.map (i ×ₘ j) ∧
      J.map ((a ≫ p) ×ₘ (b ≫ q)) = c • J.map (p ×ₘ q)
    rw [hr, hs, hr', hs']
    refine ⟨r * s, ?_, ?_⟩ <;>
      simp only [← hom_tmul, TensorProduct.smul_tmul_smul, map_smul]

omit [IsAlgClosed k] in
include hom_tmul in
/-- A pure product of nonzero arrows is nonzero. -/
theorem map_pair_ne_zero {P Q X Y : C} {f : P ⟶ Q} {g : X ⟶ Y}
    (hf : f ≠ 0) (hg : g ≠ 0) : J.map (f ×ₘ g) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hf
  let extract := (TensorProduct.lid k (X ⟶ Y)).toLinearMap ∘ₗ
    φ.rTensor (X ⟶ Y) ∘ₗ (hom P Q X Y).symm.toLinearMap
  rw [← hom_tmul]
  intro hz
  exact hg (by simpa [extract, hφ] using congrArg extract hz)

include hom_tmul in
/-- A common simple subobject lets one transfer the exterior top to another
injective. The two extensions are inverse on that simple subobject, hence
their composite acts trivially on the exterior top as well. -/
theorem exists_map_to_exterior_top {P Q S T X Y : C}
    [Simple S] [Simple T] [Simple X] [Simple Y] {p : P ⟶ X} {q : Q ⟶ Y}
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    (i : S ⟶ P) (j : T ⟶ Q) [Mono i] [Mono j] [Simple (J.obj (S, T))]
    [Injective (J.obj (P, Q))] {Z : E} [Injective Z] (n : J.obj (S, T) ⟶ Z) [Mono n] :
    ∃ f : Z ⟶ J.obj (X, Y), f ≠ 0 := by
  let m := J.map (i ×ₘ j)
  have mn : m ≠ 0 := map_pair_ne_zero k J hom hom_tmul
    (fun z => Simple.not_isZero S (IsZero.of_mono_eq_zero i z))
    (fun z => Simple.not_isZero T (IsZero.of_mono_eq_zero j z))
  have := mono_of_nonzero_from_simple mn
  let b := Injective.factorThru n m
  let c := Injective.factorThru m n
  obtain ⟨r, hr, hq'⟩ := scalar_top_socle_exterior k J hom hom_tmul hp hq i j (b ≫ c)
  have er : m = r • m := by
    change m ≫ b ≫ c = r • m at hr
    rwa [← Category.assoc, show m ≫ b = n from Injective.comp_factorThru _ _,
      show n ≫ c = m from Injective.comp_factorThru _ _] at hr
  have nr : r ≠ 0 := fun hz => mn (by simpa [hz] using er)
  have := hp.epi
  have := hq.epi
  have en : J.map (p ×ₘ q) ≠ 0 := map_pair_ne_zero k J hom hom_tmul
    (fun z => Simple.not_isZero X (IsZero.of_epi_eq_zero p z))
    (fun z => Simple.not_isZero Y (IsZero.of_epi_eq_zero q z))
  refine ⟨c ≫ J.map (p ×ₘ q), fun hz => smul_ne_zero nr en ?_⟩
  rw [← hq', Category.assoc, hz, comp_zero]

end CatLib.HopfBimodule
