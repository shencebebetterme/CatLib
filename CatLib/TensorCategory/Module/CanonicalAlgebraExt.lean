/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:58:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates

/-! # Uniqueness of the canonical comparison from its diagonal traces -/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {E : Type*} [Category* E] [FusionCategory k E]
  {I : Type*} [Fintype I] {W : I → E} [∀ i, Simple (W i)] {A : E}

/-- On a sum of pairwise nonisomorphic simples a map to the double dual is
determined by its scalar trace on each diagonal summand. -/
theorem ext_of_diagonal_traces (d : A ≅ ⨁ W)
    (distinct : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (lifts : ∀ i, W i ≅ (doubleDual E).obj (W i))
    (q q' : A ⟶ (doubleDual E).obj A)
    (hd : ∀ i, quantumDimension k ((biproduct.ι W i ≫ d.inv) ≫ q ≫
        (doubleDual E).map (d.hom ≫ biproduct.π W i)) =
      quantumDimension k ((biproduct.ι W i ≫ d.inv) ≫ q' ≫
        (doubleDual E).map (d.hom ≫ biproduct.π W i))) : q = q' := by
  classical
  let inc i := biproduct.ι W i ≫ d.inv
  let pr i := d.hom ≫ biproduct.π W i
  have total : ∑ i, pr i ≫ inc i = 𝟙 A := by
    simp only [pr,inc,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have entry (i j : I) : inc i ≫ q ≫ (doubleDual E).map (pr j) =
      inc i ≫ q' ≫ (doubleDual E).map (pr j) := by
    by_cases eq : i = j
    · subst j
      apply trace_injective k (lifts i)
      exact hd i
    · let t := lifts j
      have := Simple.of_iso t.symm
      have z (f : W i ⟶ (doubleDual E).obj (W j)) : f = 0 := by
        by_contra hn
        let := isIso_of_hom_simple hn
        exact eq (distinct _ _ ⟨asIso f ≪≫ t.symm⟩)
      exact (z _).trans (z _).symm
  have extend (i : I) : inc i ≫ q = inc i ≫ q' := by
    have add := congrArg (fun s : I → (W i ⟶ (doubleDual E).obj A) => ∑ j, s j)
      (funext fun j => (entry i j) =≫ (doubleDual E).map (inc j))
    simp only [Category.assoc,← Functor.map_comp,← Preadditive.comp_sum,← Functor.map_sum, total] at add
    have e : (doubleDual E).map (𝟙 A) = 𝟙 ((doubleDual E).obj A) := (doubleDual E).map_id A
    change inc i ≫ q ≫ (doubleDual E).map (𝟙 A) = inc i ≫ q' ≫ (doubleDual E).map (𝟙 A) at add
    rw [e, Category.comp_id, Category.comp_id] at add
    exact add
  have add := congrArg (fun s : I → (A ⟶ (doubleDual E).obj A) => ∑ i, s i)
    (funext fun i => pr i ≫= extend i)
  simpa only [← Category.assoc,← Preadditive.sum_comp,total,Category.id_comp] using add

end CatLib.CanonicalAlgebra
