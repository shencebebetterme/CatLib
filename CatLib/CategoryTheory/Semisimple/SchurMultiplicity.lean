/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.MorphismFormula
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Multiplicities in finite direct sums of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C}

/-- Morphisms into a finite direct sum: if `Y` is the direct sum of the objects `W a`, with
inclusions `i a` and projections `p a`, then the dimension of `V ⟶ Y` is the sum of the
dimensions of the spaces `V ⟶ W a`. -/
theorem finrank_hom_of_sum_comp_eq_id {A : Type*} [Fintype A] {Y : C} (W : A → C)
    (i : ∀ a, W a ⟶ Y) (p : ∀ a, Y ⟶ W a) (hip : ∀ a, i a ≫ p a = 𝟙 (W a))
    (hip' : ∀ a a', a ≠ a' → i a ≫ p a' = 0) (hsum : ∑ a, p a ≫ i a = 𝟙 Y) (V : C)
    [∀ a, Module.Finite k (V ⟶ W a)] :
    Module.finrank k (V ⟶ Y) = ∑ a, Module.finrank k (V ⟶ W a) := by
  classical
  let e : (V ⟶ Y) ≃ₗ[k] (∀ a, V ⟶ W a) :=
    { toFun := fun f a => f ≫ p a
      map_add' := fun f g => by
        funext a
        simp only [Preadditive.add_comp, Pi.add_apply]
      map_smul' := fun c f => by
        funext a
        simp only [Linear.smul_comp, Pi.smul_apply, RingHom.id_apply]
      invFun := fun g => ∑ a, g a ≫ i a
      left_inv := fun f => by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, hsum, Category.comp_id]
      right_inv := fun g => by
        funext a
        simp only
        rw [Preadditive.sum_comp, Finset.sum_eq_single a]
        · rw [Category.assoc, hip, Category.comp_id]
        · intro a' _ ha'
          rw [Category.assoc, hip' a' a ha', comp_zero]
        · intro h; exact absurd (Finset.mem_univ a) h }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

namespace Decomposition

variable {Z : C}

/-- **Multiplicities under an additive functor.** Let `T` be an additive functor and `Z` a
finite direct sum of members of a Hom-orthogonal family `X` with scalar endomorphisms. Then the
dimension of `V ⟶ T Z` is the sum over `i` of the multiplicity of `X i` in `Z` times the
dimension of `V ⟶ T (X i)`. -/
theorem finrank_hom_map {E : Type*} [Category E] [Preadditive E] [Linear k E] [Fintype I]
    (T : C ⥤ E) [T.Additive] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (hX : ∀ i, 𝟙 (X i) ≠ 0) (V : E)
    [∀ i, Module.Finite k (V ⟶ T.obj (X i))] :
    Module.finrank k (V ⟶ T.obj Z) =
      ∑ i, Module.finrank k (X i ⟶ Z) * Module.finrank k (V ⟶ T.obj (X i)) := by
  classical
  rw [finrank_hom_of_sum_comp_eq_id (fun j => T.obj (X (D.idx j))) (fun j => T.map (D.ι j))
    (fun j => T.map (D.π j)) (fun j => by rw [← T.map_comp, D.ι_π, T.map_id])
    (fun j j' h => by rw [← T.map_comp, D.ι_π_ne j j' h, T.map_zero])
    (by
      rw [← T.map_id, ← D.total, T.map_sum]
      exact Finset.sum_congr rfl fun j _ => (T.map_comp _ _).symm) V,
    D.sum_idx o hs hX fun i => Module.finrank k (V ⟶ T.obj (X i))]
  exact Finset.sum_congr rfl fun i _ => smul_eq_mul _ _

end Decomposition

end CategoryTheory.Semisimple
