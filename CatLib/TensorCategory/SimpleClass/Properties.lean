/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.SimpleClass.
-/
module
public import CatLib.TensorCategory.FusionMultiplicity.Properties
public import CatLib.TensorCategory.SimpleClassDuality

@[expose] public section
open CatLib
/-! # Isomorphism classes of simple objects: representatives and sums -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] [Fintype (SimpleClass C)]

/-- **Additivity of a cyclic trace over the simple classes.** In a locally finite semisimple
linear category over an algebraically closed field with finitely many classes of simple
objects, an additive family of maps `τ A : End A → M` with `τ (f ≫ g) = τ (g ≫ f)` satisfies
`τ A (𝟙 A) = ∑ w, dim Hom(w, A) • τ w (𝟙 w)`, the sum over the chosen representatives of the
classes of simple objects. -/
theorem cyclic_id_eq_sum_simpleClass {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) (A : C) :
    τ A (𝟙 A) = ∑ w : SimpleClass C, finrank k (w.rep ⟶ A) • τ w.rep (𝟙 w.rep) := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose A)
  exact Semisimple.cyclic_id_eq_sum_finrank τ hzero hadd hcyc (fun w : SimpleClass C => w.rep)
    SimpleClass.exists_iso_rep (fun _ _ h => SimpleClass.eq_of_nonempty_rep_iso h) e

end Sum

end CatLib.TensorCategory
