/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.FusionCategory.SphericalCover.Simples
public import CatLib.FusionCategory.Dimension.SquaredNorm.DoubleCentralizer
public import CatLib.TensorCategory.CentralizerModular
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

@[expose] public section
open CatLib
/-!
# Dimensions of a fusion subcategory and of its centralizer

In a braided fusion category `M` with trivial Müger centre over an algebraically closed field of
characteristic zero, the sums of the squared norms of the simple objects of a fusion subcategory
`D` and of its centralizer have product `dim M`
(`CatLib.TensorCategory.sum_squaredNorm_mul_sum_centralizer`), and the sum over a non-empty set of simple
objects is not zero (`CatLib.TensorCategory.sum_squaredNorm_ne_zero`).  No pivotal structure is assumed.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalCategory M] [RightRigidCategory M] [AdmitsFusion k M]

/-- An invertible simple object has squared norm `1`. -/
theorem squaredNorm_out_eq_one_of_isInvertible {a : SimpleClass M} (ha : CatLib.IsTensorInvertible a.rep) :
    squaredNorm k a.rep = 1 := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k a.rep
  rw [squaredNorm_eq_squaredNormOf k a.rep ψ, squaredNormOfIso_eq_traces k ψ]
  exact endScalar_quantumTrace_mul_eq_one_of_isInvertible k ha ψ

variable [CharZero k]

/-- The sum of the squared norms over a non-empty set of simple objects is not zero. -/
theorem sum_squaredNorm_ne_zero (S : Finset (SimpleClass M)) (hS : S.Nonempty) :
    ∑ a ∈ S, squaredNorm k a.rep ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass M) := SimpleClass.finite_of_admits k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := M)
  let _ : ∀ a : SimpleClass M, ExactPairing (a.repᘁ : M) a.rep := q
  have hsq : ∀ a, squaredNorm k a.rep = d a ^ 2 := fun a => by
    rw [squaredNorm_eq_mul_of_exactPairing k a.rep (a.repᘁ : M) (hN.leftTrace_id a)
      (hN.rightTrace_id a), sq]
  simp only [hsq]
  exact hN.sum_sq_ne_zero (SphericalCover.nonempty_decomp_out k) S hS

omit [CharZero k] in
open Classical in
/-- **Dimensions of a subcategory and of its centralizer.**  In a braided fusion category `M`
with trivial Müger centre, for a fusion subcategory `D`, the product of the sums of the squared
norms of the simple objects in `D` and of those centralizing `D` is the global dimension of
`M`. -/
theorem sum_squaredNorm_mul_sum_centralizer [BraidedCategory M] [Fintype (SimpleClass M)]
    (hM : HasTrivialMugerCenter M) (D : ObjectProperty M) [IsThickMonoidal D] :
    (∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => D a.rep), squaredNorm k a.rep) *
        ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => braidedCentralizer D a.rep),
          squaredNorm k a.rep =
      globalDim k M := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := M)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k M
  let _ := AdmitsLocallyFinite.toAbelian k M
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := M)
  let X : SimpleClass M → M := fun a => a.rep
  let Y : SimpleClass M → M := fun a => (a.repᘁ : M)
  let _ : ∀ a, ExactPairing (Y a) (X a) := q
  have hsq : ∀ a, squaredNorm k a.rep = d a ^ 2 := fun a => by
    rw [squaredNorm_eq_mul_of_exactPairing k a.rep (Y a) (hN.leftTrace_id a)
      (hN.rightTrace_id a), sq]
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k
    (AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)) Y
  have hdual : ∀ i, Nonempty (Y i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  have h1s : Simple (𝟙_ M) := AdmitsTensor.simple_unit k M
  let one : SimpleClass M := SimpleClass.of (𝟙_ M)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ M) := SimpleClass.rep_iso (𝟙_ M)
  have h1 : d one ^ 2 = 1 := by
    rw [← hsq]
    exact squaredNorm_out_eq_one_of_isInvertible k (CatLib.isTensorInvertible_unit.of_iso e1.symm)
  have key := hN.dimSq_mul_dimSq_centralizer one e1 dual hdual
    (Finset.univ.filter fun a => D a.rep) Finset.univ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit⟩)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, IsThickMonoidal.prop_of_iso D
      (hdual i).some (IsThickMonoidal.prop_rightDual k D (Finset.mem_filter.1 hi).2)⟩)
    (fun y hy z hz => by
      obtain ⟨D'⟩ := nonempty_decomposition_out k (y.rep ⊗ z.rep)
      exact ⟨D', fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        D.prop_of_retract ⟨D'.ι j, D'.π j, D'.ι_π j⟩
          (D.prop_tensor (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hz).2)⟩⟩)
    (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
    (fun y _ z _ => ⟨(nonempty_decomposition_out k (y.rep ⊗ z.rep)).some,
      fun j => Finset.mem_univ _⟩)
    (Finset.univ.filter fun a => braidedCentralizer D a.rep) {one} (fun w => ?_) (fun w => ?_)
  · rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    simp only [hsq]
    rw [key, Finset.sum_singleton, h1, mul_one]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [centralizer_iff_forall_simpleClass k D]
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit⟩,
        fun i _ => (Centralizes.unit_left (X i)).of_iso_left e1.symm⟩
    · rintro ⟨-, hw⟩
      obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hM w.rep inferInstance
        fun V _ => (centralizer_iff_forall_simpleClass k (⊤ : ObjectProperty M) _).2
          (fun a _ => hw a (Finset.mem_univ a)) V trivial
      rw [← SimpleClass.of_rep w]
      exact (SimpleClass.of_eq_iff).2 ⟨e⟩

end CatLib.TensorCategory
