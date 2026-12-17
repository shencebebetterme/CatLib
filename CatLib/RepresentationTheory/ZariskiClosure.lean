/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:14 +08:00
-/
module

public import CatLib.AlgebraicGeometry.PointContinuity
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Zariski closure of a subgroup of the units of an algebra

For a finite-dimensional k-algebra R use the closed affine realization
of its group of units by pairs (x,y) satisfying xy = yx = 1. This makes
inversion and multiplication by a fixed element linear in the ambient
coordinates. We use separate continuity only. In the Zariski topology,
joint continuity for the product topology would be too strong.

The case R = End(V) describes the algebraic envelope in EGNO 4.12.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitGroup
open SymmetricAlgebra

variable (k R : Type*) [Field k] [Ring R] [Algebra k R]

/-- Coordinates of an invertible element and its inverse. -/
def graph (g : Rˣ) : R × R := (g.val, g.inv)

/-- Evaluation of polynomial functions in the two sets of coordinates. -/
def point (g : Rˣ) : SymmetricAlgebra k (Module.Dual k (R × R)) →ₐ[k] k :=
  SymmetricAlgebra.lift (Module.Dual.eval k (R × R) (graph R g))

/-- Zariski topology on the k-points of the unit group. -/
@[instance_reducible] def zariski : TopologicalSpace Rˣ :=
  Affine.pointTopology (point k R)

variable {R}

theorem continuous_of_linear (f : Rˣ → Rˣ) (L : (R × R) →ₗ[k] (R × R))
    (h : ∀ g, graph R (f g) = L (graph R g)) :
    @Continuous _ _ (zariski k R) (zariski k R) f := by
  refine Affine.continuous_of_pullback (point k R) (point k R) f
    (SymmetricAlgebra.lift ((ι k (Module.Dual k (R × R))).comp L.dualMap)) ?_
  intro g
  apply SymmetricAlgebra.algHom_ext
  ext φ
  simp [point, h]

theorem continuous_mul_left (a : Rˣ) :
    @Continuous _ _ (zariski k R) (zariski k R) (fun x : Rˣ => a * x) :=
  continuous_of_linear k _ ((LinearMap.mulLeft k a.val).prodMap
    (LinearMap.mulRight k a.inv)) (fun _ => rfl)

theorem continuous_mul_right (a : Rˣ) :
    @Continuous _ _ (zariski k R) (zariski k R) (fun x : Rˣ => x * a) :=
  continuous_of_linear k _ ((LinearMap.mulRight k a.val).prodMap
    (LinearMap.mulLeft k a.inv)) (fun _ => rfl)

theorem continuous_inv :
    @Continuous _ _ (zariski k R) (zariski k R) (fun x : Rˣ => x⁻¹) :=
  continuous_of_linear k _ (LinearEquiv.prodComm k R R).toLinearMap (fun _ => rfl)

/-- The Zariski closure, as a subgroup. -/
def zariskiClosure (G : Subgroup Rˣ) : Subgroup Rˣ := by
  letI := zariski k R
  exact {
    carrier := closure (G : Set Rˣ)
    one_mem' := subset_closure G.one_mem
    mul_mem' := fun hx hy => map_mem_closure₂' (f := (· * ·)) (continuous_mul_left k)
      (continuous_mul_right k) hx hy (fun _ ha _ hb => G.mul_mem ha hb)
    inv_mem' := fun hx => map_mem_closure (continuous_inv k) hx (fun _ h => G.inv_mem h) }

theorem le_zariskiClosure (G : Subgroup Rˣ) : G ≤ zariskiClosure k G := by
  let := zariski k R
  exact subset_closure

theorem isClosed_zariskiClosure (G : Subgroup Rˣ) :
    @IsClosed Rˣ (zariski k R) (zariskiClosure k G : Set Rˣ) := by
  let := zariski k R
  exact isClosed_closure

/-- Linear equations on the first coordinates cut out closed sets. -/
theorem isClosed_fiber (φ : R →ₗ[k] k) (c : k) :
    @IsClosed Rˣ (zariski k R) {g | φ g.val = c} := by
  let := zariski k R
  let π : Rˣ → PrimeSpectrum (SymmetricAlgebra k (Module.Dual k (R × R))) :=
    fun g => ⟨RingHom.ker (point k R g), RingHom.ker_isPrime _⟩
  let z := ι k (Module.Dual k (R × R)) (φ.comp (LinearMap.fst k R R)) - algebraMap k _ c
  have cont : Continuous π := continuous_induced_dom
  have eq : {g : Rˣ | φ g.val = c} = π ⁻¹' PrimeSpectrum.zeroLocus {z} := by
    ext g
    rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change φ g.val = c ↔ z ∈ RingHom.ker (point k R g)
    rw [RingHom.mem_ker]
    simp [z, point, graph, sub_eq_zero]
  rw [eq]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage cont

/-- In particular all rational points are closed. -/
theorem isClosed_point (a : Rˣ) : @IsClosed Rˣ (zariski k R) {a} := by
  let := zariski k R
  apply isClosed_of_closure_subset
  intro g hg
  apply Units.ext
  apply Module.eval_apply_injective k
  ext φ
  exact closure_minimal (fun _ h => by
    rw [Set.mem_singleton_iff] at h
    subst_vars
    rfl) (isClosed_fiber k φ (φ a.val)) hg

/-- The linear span of a group of operators is unchanged by Zariski closure. -/
theorem span_zariskiClosure (G : Subgroup Rˣ) :
    Submodule.span k (Units.val '' (zariskiClosure k G : Set Rˣ)) =
      Submodule.span k (Units.val '' (G : Set Rˣ)) := by
  let := zariski k R
  apply le_antisymm _ (Submodule.span_mono (Set.image_mono (le_zariskiClosure k G)))
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  by_contra hn
  obtain ⟨φ,ne,le⟩ := Submodule.exists_le_ker_of_notMem hn
  apply ne
  apply closure_minimal _ (isClosed_fiber k φ 0) hg
  exact fun a ha => le (Submodule.subset_span ⟨a,ha,rfl⟩)

end CatLib.UnitGroup
