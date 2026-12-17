/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:13:18 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Uniqueness of a cyclic trace on a semisimple object -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [∀ X : C, Module.Finite k (X ⟶ X)]

/-- Two linear traces with tr(fg) = tr(gf) agree on every finite sum of
simples if they assign the same dimension to each simple object. -/
theorem IsFiniteSemisimple.cyclic_trace_ext {X : C} (ss : IsFiniteSemisimple X)
    (t u : ∀ Y : C, (Y ⟶ Y) →ₗ[k] k)
    (ht : ∀ {Y Z : C} (f : Y ⟶ Z) (g : Z ⟶ Y), t Y (f ≫ g) = t Z (g ≫ f))
    (hu : ∀ {Y Z : C} (f : Y ⟶ Z) (g : Z ⟶ Y), u Y (f ≫ g) = u Z (g ≫ f))
    (dim : ∀ (Y : C) [Simple Y], t Y (𝟙 Y) = u Y (𝟙 Y)) (f : X ⟶ X) :
    t X f = u X f := by
  classical
  obtain ⟨n,V,s,⟨e⟩⟩ := ss
  let inc (i : Fin n) := biproduct.ι V i ≫ e.inv
  let pr (i : Fin n) := e.hom ≫ biproduct.π V i
  have total : ∑ i, pr i ≫ inc i = 𝟙 X := by
    simp only [pr,inc,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  have split : f = ∑ i, pr i ≫ (inc i ≫ f) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp,total,Category.id_comp]
  rw [split,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := s i
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k ((inc i ≫ f) ≫ pr i)
  rw [ht,hu,← hc,map_smul,map_smul,dim]

end CatLib
