/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.SimpleClass.
-/
module
public import Canon.Lemmas.TensorCat.FusionMultiplicity.Additional
public import Canon.Lemmas.TensorCat.SimpleClass

@[expose] public section
/-! # Isomorphism classes of simple objects: representatives and sums -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [Fintype (SimpleClass C)]

/-- **Additivity of a cyclic trace over the simple classes.** In a locally finite semisimple
linear category over an algebraically closed field with finitely many classes of simple
objects, an additive family of maps `τ A : End A → M` with `τ (f ≫ g) = τ (g ≫ f)` satisfies
`τ A (𝟙 A) = ∑ w, dim Hom(w, A) • τ w (𝟙 w)`, the sum over the chosen representatives of the
classes of simple objects. -/
theorem cyclic_id_eq_sum_simpleClass {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) (A : C) :
    τ A (𝟙 A) = ∑ w : SimpleClass C, finrank k (w.out ⟶ A) • τ w.out (𝟙 w.out) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k A)
  exact Semisimple.cyclic_id_eq_sum_finrank τ hzero hadd hcyc (fun w : SimpleClass C => w.out)
    SimpleClass.exists_nonempty_iso_out (fun _ _ h => SimpleClass.eq_of_nonempty_out_iso h) e

end Sum

end TensorCat
