/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:52 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Testing preservation of finite projectives on the regular module -/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u
variable {R : Type u} [Ring R] {C : Type*} [Category* C] [Preadditive C]

/-- A finite projective is a summand of a finite sum of regular modules.
An additive functor into a preadditive category therefore sends it to a
projective if it sends the regular module to one. -/
theorem projective_map_of_regular (F : ModuleCat.{u} R ⥤ C) [F.Additive]
    (h : Projective (F.obj (ModuleCat.of R R)))
    (M : ModuleCat.{u} R) [Module.Finite R M] [Projective M] :
    Projective (F.obj M) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R M
  let N := ModuleCat.of R (Fin n → R)
  let P := ModuleCat.of R R
  let q : N ⟶ M := ModuleCat.ofHom p
  let : Epi q := (ModuleCat.epi_iff_surjective _).mpr hp
  let s := Projective.factorThru (𝟙 M) q
  let u (i : Fin n) : N ⟶ P := ModuleCat.ofHom (LinearMap.proj i)
  let v (i : Fin n) : P ⟶ N := ModuleCat.ofHom (LinearMap.single R (fun _ => R) i)
  have total : ∑ i, u i ≫ v i = 𝟙 N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_sum,LinearMap.sum_apply]
    exact Finset.univ_sum_single x
  have eq : ∑ i, F.map (s ≫ u i) ≫ F.map (v i ≫ q) = 𝟙 _ := by
    simp only [← F.map_comp, Category.assoc]
    simp only [← F.map_sum, ← Preadditive.comp_sum,
      ← Category.assoc _ _ q, ← Preadditive.sum_comp, total, Category.comp_id,
      s, Projective.factorThru_comp, F.map_id]
  constructor
  intro X Y f g _
  let b (i : Fin n) := Projective.factorThru (F.map (v i ≫ q) ≫ f) g
  refine ⟨∑ i, F.map (s ≫ u i) ≫ b i, ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, b, Projective.factorThru_comp]
  simp only [← Category.assoc _ _ f, ← Preadditive.sum_comp, eq, Category.id_comp]

end CatLib
