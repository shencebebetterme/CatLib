/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:21:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Parameter

/-! # Finite freeness over a power-series subring
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing PowerSeries
variable {k R : Type} [Field k] [CommRing R] [IsLocalRing R] {x : R}

variable [IsDomain R] [IsNoetherianRing R] [Finite (ResidueField R)]

theorem Curve.free [Algebra (PowerSeries k) R] (h : Curve R)
    (e : algebraMap (PowerSeries k) R X ∈ maximalIdeal R)
    (ne : algebraMap (PowerSeries k) R X ≠ 0) :
    Module.Finite (PowerSeries k) R ∧ Module.Free (PowerSeries k) R := by
  let I : Ideal (PowerSeries k) := Ideal.span {X}
  let f := algebraMap (PowerSeries k) R
  have m : I.map f = Ideal.span {f X} := by simp only [I,Ideal.map_span,image_singleton]
  have : IsHausdorff I R := by
    apply (IsHausdorff.map_algebraMap_iff (S := R) (I := I)).mp
    rw [m]
    exact IsHausdorff.of_isLocalRing _ _ (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr e))
  obtain ⟨n,t⟩ := h _ ne
  have : Finite (R ⧸ I.map f) := quotient_finite (m.symm ▸ t)
  have a : Module.Finite (PowerSeries k) R := finite_of_finite_reduction I
  have : Module.IsTorsionFree (PowerSeries k) R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (parameter_injective f ne)
  exact ⟨a,Module.free_of_finite_type_torsion_free'⟩

variable [IsAdicComplete (maximalIdeal R) R]

theorem Curve.parameterize (h : Curve R) (k : Type) [Field k] [Algebra k R] (a : Infinite R) :
    ∃ (_ : Algebra (PowerSeries k) R), Module.Finite (PowerSeries k) R ∧
      Module.Free (PowerSeries k) R ∧
      ∃ d : ℕ, maximalIdeal R ^ d ≤ Ideal.span {algebraMap (PowerSeries k) R X} := by
  have m : maximalIdeal R ≠ ⊥ := by
    intro z
    have j : Injective (residue R) := by
      rw [RingHom.injective_iff_ker_eq_bot]
      exact (Ideal.mk_ker (I := maximalIdeal R)).trans z
    have := Finite.of_injective _ j
    exact a.false
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m
  obtain ⟨F,e⟩ := parameter (k := k) hx
  let _ := F.toAlgebra
  have q : algebraMap (PowerSeries k) R X = x := e
  obtain ⟨m,j⟩ := h.free (k := k) (by rw [q]; exact hx) (by rw [q]; exact nx)
  exact ⟨inferInstance,m,j,h _ (by rw [q]; exact nx)⟩

omit [IsDomain R] [IsNoetherianRing R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] in
theorem series_bound [Algebra (PowerSeries k) R] {d : ℕ}
    (u : maximalIdeal R ^ d ≤ Ideal.span {algebraMap (PowerSeries k) R X}) {n : ℕ}
    (h : x ∈ maximalIdeal R ^ (d*n)) :
    ∃ y : R, x = (PowerSeries.X ^ n : PowerSeries k) • y := by
  rw [pow_mul] at h
  have e := Ideal.pow_right_mono u n h
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at e
  obtain ⟨w,m⟩ := e
  exact ⟨w,by rw [Algebra.smul_def,map_pow,m]⟩

end CatLib.Frobenius.Deformation
