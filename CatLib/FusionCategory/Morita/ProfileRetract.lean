/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:52:36 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ActionColumns

/-! # Retracts from comparison of simple multiplicities

Include the copies of each simple in the smaller object among the
copies in the larger one. The corresponding biproduct projections
give a retraction on the underlying objects.
-/

@[expose] public section
namespace CatLib.MixedGram
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false

/-- Componentwise comparison of all simple multiplicities exhibits
`X` as a retract of `Y`, with maps `i` and `p` satisfying `i ≫ p = 𝟙 X`. -/
theorem retract_of_multiplicity_le (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (X Y : C)
    (le : ∀ s : SimpleClass C, Module.finrank k (s.rep ⟶ X) ≤ Module.finrank k (s.rep ⟶ Y)) :
    ∃ i : X ⟶ Y, ∃ p : Y ⟶ X, i ≫ p = 𝟙 X := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let m (Z : C) (s : SimpleClass C) := Module.finrank k (s.rep ⟶ Z)
  let J (Z : C) := (s : SimpleClass C) × Fin (m Z s)
  let V (Z : C) (j : J Z) := j.1.rep
  let e (Z : C) : Z ≅ ⨁ V Z :=
    (IsMultifusionCategory.semisimple (k := k) Z).isoSimpleBiproduct k (m Z)
      (fun s => by simp [simpleClass_hom_finrank, m])
  let f : J X ↪ J Y := Function.Embedding.sigmaMap (Function.Embedding.refl _)
    fun s => Fin.castLEEmb (le s)
  let i : ⨁ V X ⟶ ⨁ V Y := biproduct.desc fun j => biproduct.ι (V Y) (f j)
  let p : ⨁ V Y ⟶ ⨁ V X := biproduct.lift fun j => biproduct.π (V Y) (f j)
  have split : i ≫ p = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
    simp only [i, p, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π,
      Category.id_comp]
    by_cases h : a = b
    · subst b
      rw [biproduct.ι_π_self, biproduct.ι_π_self]
      rfl
    · rw [biproduct.ι_π_ne _ (f.injective.ne h), biproduct.ι_π_ne _ h]
  refine ⟨(e X).hom ≫ i ≫ (e Y).inv, (e Y).hom ≫ p ≫ (e X).inv, ?_⟩
  simp [reassoc_of% split]

end CatLib.MixedGram
