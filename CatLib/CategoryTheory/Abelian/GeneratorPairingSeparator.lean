/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:44:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.GeneratorPairing
public import CatLib.TensorCategory.Tannaka.Separator

/-! # Applying the generator pairing to a separator

In a Hom-finite abelian category, projectivity splits the canonical
epimorphism from a sum of copies of a separator. Taking the individual
components gives exactly the decomposition required for the pairing.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.GeneratorPairing

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A separator with finite-dimensional maps to every projective gives the
required factorizations of the projective identities. -/
theorem generatesProjectives_of_separator (k : Type*) [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] {Q : C} (sep : IsSeparator Q)
    (fin : ∀ P : C, [Projective P] → FiniteDimensional k (Q ⟶ P)) : GeneratesProjectives Q := by
  intro P proj
  let := fin P
  obtain ⟨n, ⟨r⟩⟩ := projective_retract_of_separator k sep P
  let V (_ : Fin n) := Q
  refine ⟨n, fun j => r.i ≫ biproduct.π V j, fun j => biproduct.ι V j ≫ r.r, ?_⟩
  calc
    _ = r.i ≫ (∑ j, biproduct.π V j ≫ biproduct.ι V j) ≫ r.r := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 P := by rw [biproduct.total, Category.id_comp, r.retract]

end CatLib.GeneratorPairing
