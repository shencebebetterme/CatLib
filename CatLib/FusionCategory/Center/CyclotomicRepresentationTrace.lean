/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:44:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.RationalSurjection
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.RepresentationTraces
public import CatLib.FusionRing.Dimension.CentralAverageTrace
public import CatLib.FusionRing.RepresentationIntegrality
public import CatLib.NumberTheory.CyclotomicIntegerNorm

/-! # Representation traces of spherical fusion rings

The character of a central average is the trace of a representation of the
modular center. Restriction of scalars along the row-ring isomorphism places
that trace in the field of the S-matrix. Casimir descent recovers the trace on
the original Grothendieck ring without an irreducibility assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Module GrothendieckRing IntermediateField
open scoped IntermediateField Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type*} {C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
variable {V : Type*} [AddCommGroup V]

/-- Over an algebraically closed field of characteristic zero, a field
containing the modular center's S-matrix contains every representation trace. -/
theorem trace_mem_spherical_center_field [Module k V] [FiniteDimensional k V]
    (p : PivotalStructure C) (hs : p.IsSpherical) (E : IntermediateField ℚ k)
    (entries : letI := fusionCategory_center k C
      ∀ i j : SimpleClass (Center C), (ribbonCenterOfSpherical k p hs).sMatrix k i j ∈ E)
    (ρ : GrothendieckRing C →+* Module.End k V) (x : GrothendieckRing C) :
    LinearMap.trace k V (ρ x) ∈ E := by
  let := FusionCategory.center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let r := ribbonCenterOfSpherical k p hs
  have hm := centerRibbon_isModular_over k p hs
  let D := modularDatumOfRibbon (C := Center C) k r hm
  let Q := categorificationOfRibbon (C := Center C) k r hm
  let B := GrothendieckRing.semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C := C) k)
  apply B.trace_mem_of_centralAverage ρ E.toSubmodule _ x
  intro y
  obtain ⟨z,equality⟩ := exists_centralForget_average k y
  let σ := ρ.comp ((mapTensor (Center.forget C)).comp Q.ringEquiv.toRingHom)
  have t := D.trace_mem_of_sMatrix E entries σ (Q.ringEquiv.symm z)
  rw [← equality]
  change LinearMap.trace k V (ρ (mapTensor (Center.forget C) (Q.ringEquiv (Q.ringEquiv.symm z)))) ∈ E at t
  rw [Q.ringEquiv.apply_symm_apply] at t
  exact t

section Complex
variable {A : Type*} [Category* A] [FusionCategory ℂ A] [Fintype (SimpleClass A)]
    [Module ℂ V] [FiniteDimensional ℂ V]

/-- For a complex spherical fusion category a single cyclotomic integer
ring contains the traces on every virtual object. -/
theorem spherical_representation_traces_cyclotomic (p : PivotalStructure A) (hs : p.IsSpherical)
    (ρ : GrothendieckRing A →+* Module.End ℂ V) :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, LinearMap.trace ℂ V (ρ x) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  let := FusionCategory.center ℂ A
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center A)
  let := Fintype.ofFinite (SimpleClass (Center A))
  obtain ⟨n,ζ,pos,root,entries⟩ := sMatrix_cyclotomic (C := Center A) (ribbonCenterOfSpherical ℂ p hs)
  let : NeZero n := ⟨pos.ne'⟩
  let : Module.Finite ℤ (GrothendieckRing A) := Module.Finite.of_basis (simpleBasis ℂ)
  refine ⟨n,ζ,pos,root,fun x => (mem_cyclotomicRing_iff_isIntegral root
    (trace_mem_spherical_center_field p hs ℚ⟮ζ⟯ entries ρ x)).mpr ?_⟩
  exact integral_trace_of_integral_endomorphism ((IsIntegral.of_finite ℤ x).map ρ.toIntAlgHom)
end Complex
end CatLib.FusionCenter

