/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.RingTheory.Frobenius.ClassicallySeparable
public import CatLib.TensorCategory.EndRing
public import CatLib.TensorCategory.SemisimpleDirectSum

@[expose] public section
open CatLib
/-!
# A generator with separable endomorphism algebra

A finite semisimple linear category over a perfect field has an object `g` of which every
object is a direct summand of a finite direct sum of copies, and whose endomorphism algebra
is separable (`CatLib.AdmitsFiniteAbelian.exists_separable_generator`): the direct sum of a
list of simple objects that contains a copy of every simple object. Every object is a finite
direct sum of simple objects, each of them a direct summand of `g`; and the endomorphism
algebra of `g` is semisimple and finite dimensional, hence separable over a perfect field.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A finite semisimple linear category over a perfect field has a generator with separable
endomorphism algebra: an object `g` such that the identity of every object `q` is a finite sum
of morphisms that factor through `g`, and such that the algebra of endomorphisms of `g` is
separable. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.exists_separable_generator (k : Type w) [Field k] [PerfectField k]
    (Q : Type u) [Category.{v} Q] [Preadditive Q] [Linear k Q] [AdmitsFiniteAbelian k Q]
    [HasSimpleBiproducts Q] :
    ∃ g : Q, (∀ q : Q, ∃ (n : ℕ) (a : Fin n → (q ⟶ g)) (b : Fin n → (g ⟶ q)),
      ∑ t, a t ≫ b t = 𝟙 q) ∧ Frobenius.IsSeparableAlgebra k (End g) := by
  obtain ⟨ab, hab⟩ := AdmitsLocallyFinite.abelian (k := k) (C := Q)
  subst hab
  have hbi : HasFiniteBiproducts Q := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, hS, hall⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := Q)
  refine ⟨⨁ S, fun q => ?_, ?_⟩
  · obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose q
    choose i hi using fun t => hall (T t) (hT t)
    let φ : ∀ t, T t ≅ S (i t) := fun t => (hi t).some
    refine ⟨m, fun t => e.hom ≫ b.π t ≫ (φ t).hom ≫ biproduct.ι S (i t),
      fun t => biproduct.π S (i t) ≫ (φ t).inv ≫ b.ι t ≫ e.inv, ?_⟩
    have hterm : ∀ t, (e.hom ≫ b.π t ≫ (φ t).hom ≫ biproduct.ι S (i t)) ≫
        biproduct.π S (i t) ≫ (φ t).inv ≫ b.ι t ≫ e.inv =
        e.hom ≫ (b.π t ≫ b.ι t) ≫ e.inv := by
      intro t
      simp only [Category.assoc, biproduct.ι_π_self_assoc, Iso.hom_inv_id_assoc]
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  · have hss : IsSemisimpleRing (End (⨁ S)) :=
      isSemisimpleRing_end_of_bicone (biproduct.bicone S) (biproduct.isBilimit S) hS
    have hfin : FiniteDimensional k (End (⨁ S)) :=
      have := AdmitsLocallyFinite.finite_hom (k := k) (⨁ S) (⨁ S)
      Module.Finite.equiv (End.linearEquiv (R := k)).symm
    exact Frobenius.IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField k (End (⨁ S))

end CatLib.TensorCategory
