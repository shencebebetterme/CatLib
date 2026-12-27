/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1461.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

/-! # Presentations of zeroth homology by generators and relations -/

open CategoryTheory

namespace ChainComplex

universe u w

/-- A quotient of degree zero by the image of the first differential computes zeroth
homology. The isomorphism on cycles is induced by the specified presentation. -/
theorem exists_homologyZeroIso_quotient {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{w} R) ℕ) {V : Type w} [AddCommGroup V] [Module R V]
    (e : (K.X 0 : Type w) ≃ₗ[R] V) (S : Submodule R V)
    (hS : LinearMap.range (e.toLinearMap ∘ₗ (K.d 1 0).hom) = S) :
    ∃ a : K.homology 0 ≅ ModuleCat.of R (V ⧸ S),
      K.homologyπ 0 ≫ a.hom = K.iCycles 0 ≫ ModuleCat.ofHom (S.mkQ ∘ₗ e.toLinearMap) := by
  let q : K.X 0 ⟶ ModuleCat.of R (V ⧸ S) := ModuleCat.ofHom (S.mkQ ∘ₗ e.toLinearMap)
  have he : LinearMap.range (K.d 1 0).hom = LinearMap.ker q.hom := by
    ext x
    change (∃ y, (K.d 1 0).hom y = x) ↔ Submodule.Quotient.mk (e x) = (0 : V ⧸ S)
    rw [Submodule.Quotient.mk_eq_zero, ← hS]
    exact exists_congr fun y => e.injective.eq_iff.symm
  have hd : K.d 1 0 ≫ q = 0 :=
    ModuleCat.hom_ext (LinearMap.range_le_ker_iff.mp he.le)
  have := (K.isIso_descOpcycles_iff q hd).2
    ⟨ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ he,
      (ModuleCat.epi_iff_surjective _).mpr ((Submodule.mkQ_surjective S).comp e.surjective)⟩
  refine ⟨K.isoHomologyι₀ ≪≫ @asIso _ _ _ _ _ this, ?_⟩
  rw [Iso.trans_hom, asIso_hom, HomologicalComplex.isoHomologyι_hom,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]

end ChainComplex
