/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:13:02 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Recognizing a simple object by its multiplicities -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable (K : Type*) [Field K] [IsAlgClosed K] {C : Type*} [Category* C] [Abelian C]
  [Linear K C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory K C] [Fintype (SimpleClass C)]

/-- A multiplicity vector concentrated once at a simple class determines the
object up to isomorphism. -/
theorem iso_of_simple_multiplicities (T : C) (u : SimpleClass C)
    (h : ∀ i : SimpleClass C, Module.finrank K (i.rep ⟶ T) = if i = u then 1 else 0) :
    Nonempty (T ≅ u.rep) := by
  classical
  have hu := h u
  simp at hu
  have e := hom_finrank_map_eq_sum_simples K (𝟭 C) T T
  change Module.finrank K (T ⟶ T) = ∑ i : SimpleClass C, Module.finrank K (i.rep ⟶ T) *
    Module.finrank K (T ⟶ i.rep) at e
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [← simple_hom_finrank_swap K u.rep T, hu] at e
  let w : End T ≃ₗ[K] (T ⟶ T) := End.linearEquiv
  have dim : Module.finrank K (End T) = 1 := w.finrank_eq.trans e
  let : FiniteDimensional K (End T) := w.symm.finiteDimensional
  let : Nontrivial (End T) := (Module.finrank_pos_iff (R := K)).mp (by omega)
  let : Simple T := (IsMultifusionCategory.semisimple (k := K) T).simple_of_scalar_end K
    ⟨(algebraMap K _).injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap K (End T)) (by rw [Module.finrank_self, dim])).mp (algebraMap K _).injective⟩
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank K (u.rep ⟶ T) by omega)
  let := (isIso_iff_nonzero f).mpr hf
  exact ⟨(asIso f).symm⟩

end CatLib
