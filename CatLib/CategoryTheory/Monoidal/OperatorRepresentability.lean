/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:13:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorRadical
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-!
# Representability of operator families on a semisimple category

A character class on a finite sum is determined by its restrictions to
the summands, since `1 = ∑ᵢ ιᵢ πᵢ`. Hence a single family `u ∈ S(A)`
represents `S(−)/rad` once its universal property holds on each chosen
simple representative. Neither rigidity nor algebraic closure is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits OperatorFamily
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {W : ℕ → C} {X Y A : C}

section Additive
variable [Preadditive C] [MonoidalPreadditive C]

/-- Substituting a finite sum of maps is additive in the parameter. -/
theorem OperatorFamily.pre_sum (a : OperatorFamily W X) {I : Type*} (s : Finset I)
    (f : I → (Y ⟶ X)) : a.pre (∑ i ∈ s, f i) = ∑ i ∈ s, a.pre (f i) := by
  let L : (Y ⟶ X) →+ OperatorFamily W Y := ⟨⟨a.pre, a.pre_zero⟩, a.pre_add⟩
  exact map_sum L f s

variable [SymmetricCategory C] {k : Type*} [Field k] [Linear k C] {S : OperatorSystem k W}
    {χ : S.Character}

/-- A finite resolution of the identity detects equality modulo the radical. -/
theorem OperatorSystem.Character.Equivalent.of_resolution {I : Type*} [Fintype I]
    (V : I → C) (ι : ∀ i, V i ⟶ X) (π : ∀ i, X ⟶ V i)
    (ht : ∑ i, π i ≫ ι i = 𝟙 X) {a b : OperatorFamily W X}
    (h : ∀ i, χ.Equivalent (a.pre (ι i)) (b.pre (ι i))) :
    χ.Equivalent a b := by
  have e := OperatorSystem.Character.Equivalent.sum (χ := χ) Finset.univ
    (fun i _ => (h i).pre (π i))
  simp only [pre_comp, ← pre_sum, ht, pre_id] at e
  exact e

end Additive

namespace OperatorSystem.Character

attribute [local instance] Abelian.hasFiniteBiproducts
variable [Abelian C] [MonoidalPreadditive C] [SymmetricCategory C] {k : Type*} [Field k]
    [Linear k C] {S : OperatorSystem k W} (χ : S.Character)

/-- Equality on every summand suffices to identify two families
on a finite semisimple object, modulo the character radical. -/
theorem equivalent_of_summands {n : ℕ} (v : Fin n → C) (e : X ≅ ⨁ v)
    {a b : OperatorFamily W X}
    (h : ∀ j, χ.Equivalent (a.pre (biproduct.ι v j ≫ e.inv))
      (b.pre (biproduct.ι v j ≫ e.inv))) : χ.Equivalent a b := by
  refine Equivalent.of_resolution v (fun j => biproduct.ι v j ≫ e.inv)
    (fun j => e.hom ≫ biproduct.π v j) ?_ h
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π v _)]
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- The canonical map `Hom(X,A) → S(X)/rad`, `f ↦ [u ∘ f]`, is bijective
for every finite semisimple `X` if it is bijective on simple representatives. -/
theorem isUniversal_of_simples (ss : ∀ X : C, IsFiniteSemisimple X)
    (u : OperatorFamily W A) (hu : u ∈ S.space A)
    (surj : ∀ (i : SimpleClass C) (a : OperatorFamily W i.rep), a ∈ S.space i.rep →
      ∃ f : i.rep ⟶ A, χ.Equivalent a (u.pre f))
    (inj : ∀ (i : SimpleClass C) {f g : i.rep ⟶ A}, χ.Equivalent (u.pre f) (u.pre g) → f = g) :
    χ.IsUniversal u where
  mem := hu
  surj {X} a ha := by
    obtain ⟨n, v, ⟨e⟩⟩ := (ss X).exists_rep_decomposition
    let D (j : Fin n) := (v j).rep
    choose f hf using fun j => surj (v j) _ (S.pre ha (biproduct.ι D j ≫ e.inv))
    refine ⟨e.hom ≫ biproduct.desc f, χ.equivalent_of_summands D e ?_⟩
    intro j
    rw [pre_comp, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_desc]
    exact hf j
  inj {X f g} h := by
    refine Semisimple.map_ext_simple (𝟭 C) (ss X) ?_
    intro i p
    apply inj i
    simpa only [pre_comp, Functor.id_map] using h.pre p

end OperatorSystem.Character
end CatLib
