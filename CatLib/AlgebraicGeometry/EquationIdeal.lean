/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:41:41 +08:00
-/
module

public import CatLib.AlgebraicGeometry.FamilyAlgebra
public import CatLib.AlgebraicGeometry.PolyMap
import CatLib.AlgebraicGeometry.DenseSpecialization

/-! # The ideal of a vector-valued polynomial equation

The unknown ranges over a finite-dimensional vector space. The space of
equations can be arbitrarily large. Finitely many of its scalar components
generate the same ideal. Over an algebraically closed field, properness of
the ideal is equivalent to existence of a simultaneous zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open PolyMap

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W]

/-- The coordinate algebra of the entire space is the subalgebra generated
by all linear functionals. -/
theorem familyAlgebra_id (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    familyAlgebra k (id : V → V) = polyFun k V := by
  let b := Module.finBasis k V
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact coe_mem_polyFun (b.coord i)
  · apply Algebra.adjoin_le
    rintro _ ⟨l,rfl⟩
    have e : (l : V → k) = ∑ i, l (b i) • (b.coord i : V → k) := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Module.Basis.coord_apply]
      simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using (congrArg l (b.sum_repr x)).symm
    change (l : V → k) ∈ familyAlgebra k (id : V → V)
    rw [e]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Family.coord k (id : V → V) i).property (l (b i))

/-- Every rational point of the polynomial coordinate algebra evaluates
functions at a single vector. -/
theorem Family.point_surjective :
    Function.Surjective (point k (id : V → V)) := by
  intro p
  let b := Module.finBasis k V
  let u := fun i => p (coord k (id : V → V) i)
  refine ⟨b.equivFun.symm u,hom_ext k id fun i => ?_⟩
  rw [point_coord]
  exact congrFun (b.equivFun.apply_symm_apply u) i

/-- For a finitely generated algebra, a family covering all points over
an algebraically closed extension detects properness of every ideal. -/
theorem proper_iff_of_point_surjective {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    {A X : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {point : X → A →ₐ[k] K}
    (surj : Function.Surjective point) (I : Ideal A) :
    I ≠ ⊤ ↔ ∃ x, I ≤ RingHom.ker (point x) := by
  constructor
  · intro h
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
    obtain ⟨q⟩ := exists_generic_point (algebraMap k K).injective (algebraMap k (A ⧸ I)).injective
    obtain ⟨x,hx⟩ := surj (q.comp (Ideal.Quotient.mkₐ k I))
    refine ⟨x,?_⟩
    rw [hx]
    intro a ha
    change q (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  · rintro ⟨x,hx⟩
    exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) hx

namespace EquationIdeal
variable {p : V → W} (hp : IsPolyMap k p)

/-- Apply one linear functional to the vector of equations. -/
def component (l : Module.Dual k W) : familyAlgebra k (id : V → V) :=
  ⟨fun x => l (p x),by rw [familyAlgebra_id]; exact hp l⟩

end EquationIdeal

/-- The scalar components generate an ideal in polynomial functions on
the space of unknowns. -/
def equationIdeal {p : V → W} (hp : IsPolyMap k p) : Ideal (familyAlgebra k (id : V → V)) :=
  Ideal.span (Set.range (EquationIdeal.component hp))

namespace EquationIdeal
variable {p : V → W} (hp : IsPolyMap k p)

/-- Joining two systems of equations adds their ideals. -/
theorem prod {U : Type*} [AddCommGroup U] [Module k U] {q : V → U}
    (hq : IsPolyMap k q) :
    equationIdeal (hp.prodMk hq) = equationIdeal hp ⊔ equationIdeal hq := by
  apply le_antisymm
  · rw [equationIdeal, Ideal.span_le, Set.range_subset_iff]
    intro l
    let a := l.comp (LinearMap.inl k W U)
    let b := l.comp (LinearMap.inr k W U)
    have e : component (hp.prodMk hq) l = component hp a + component hq b := by
      apply Subtype.ext
      funext x
      change l (p x,q x) = l (p x,0) + l (0,q x)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [e]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.subset_span (Set.mem_range_self a),
      _, Ideal.subset_span (Set.mem_range_self b), rfl⟩
  · apply sup_le
    · rw [equationIdeal, Ideal.span_le, Set.range_subset_iff]
      exact fun l => Ideal.subset_span ⟨l.comp (LinearMap.fst k W U), rfl⟩
    · rw [equationIdeal, Ideal.span_le, Set.range_subset_iff]
      exact fun l => Ideal.subset_span ⟨l.comp (LinearMap.snd k W U), rfl⟩

/-- A zero is equivalently a point annihilating the equation ideal. -/
theorem le_ker_iff (x : V) :
    equationIdeal hp ≤ RingHom.ker (Family.point k id x) ↔ p x = 0 := by
  rw [equationIdeal,Ideal.span_le,Set.range_subset_iff]
  exact Module.forall_dual_apply_eq_zero_iff k (p x)

/-- No finite-dimensionality assumption on the target of the equation is needed. -/
theorem finite_components :
    ∃ s : Finset (familyAlgebra k (id : V → V)), ↑s ⊆ Set.range (component hp) ∧
      equationIdeal hp = Ideal.span (s : Set _) := by
  have := familyAlgebra_finiteType k (id : V → V)
  have := Algebra.FiniteType.isNoetherianRing k (familyAlgebra k (id : V → V))
  exact (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (equationIdeal hp))

theorem proper_iff [IsAlgClosed k] :
    equationIdeal hp ≠ ⊤ ↔ ∃ x, p x = 0 := by
  have := familyAlgebra_finiteType k (id : V → V)
  rw [proper_iff_of_point_surjective Family.point_surjective]
  simp only [le_ker_iff]

end EquationIdeal
end CatLib.Affine
