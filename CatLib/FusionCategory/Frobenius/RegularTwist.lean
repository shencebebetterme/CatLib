/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:11:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InertiaDetector
public import CatLib.FusionCategory.Frobenius.CurvePlaces
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Frobenius traces with a finite regular representation

The trace vanishes outside the kernel of the finite quotient. On that
kernel it is the size of the quotient times the original trace. Purity
follows by passing to that power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {G F V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]

namespace regularTwist

variable (f : G →* F) {ρ τ : Representation ℂ G V} {g : G}

theorem trivial (h : ρ g = 1) (k : f g = 1) : regularTwist f ρ g = 1 := by
  ext u i
  change ρ g (u (i * f g)) = u i
  rw [h,k,mul_one,End.one_apply]

private def shift (a : F) : End ℂ V →ₗ[ℂ] End ℂ (F → V) where
  toFun T := LinearMap.pi fun i => T.comp (LinearMap.proj (i*a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cont [TopologicalSpace G] [IsTopologicalGroup G] {K : Type} [NormedField K]
    {κ : ℂ →+* K} (c : PlaceContinuous κ ρ) (o : IsOpen (f.ker : Set G)) :
    PlaceContinuous κ (regularTwist f ρ) := by
  intro l
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((c.map (shift (f x)) l).continuousAt (x := x)).congr
  have a : x ∈ (fun y => x⁻¹*y) ⁻¹' (f.ker : Set G) := by
    change x⁻¹*x ∈ f.ker
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [(o.preimage (continuous_const.mul continuous_id)).mem_nhds a] with y hy
  have eq : f (x⁻¹*y) = 1 := hy
  rw [map_mul,map_inv,inv_mul_eq_one] at eq
  rw [eq]
  rfl

variable [Finite F] [FiniteDimensional ℂ V]

theorem trace (ρ : Representation ℂ G V) (g : G) [Decidable (f g = 1)] :
    character (regularTwist f ρ) g =
      if f g = 1 then (Nat.card F : ℂ) * character ρ g else 0 := by
  classical
  let := Fintype.ofFinite F
  let L (i : F) := single ℂ (fun _ : F => V) i
  let R (i : F) : (F → V) →ₗ[ℂ] V := (ρ g).comp (proj (i * f g))
  have e : regularTwist f ρ g = ∑ i, (L i).comp (R i) := by
    apply LinearMap.ext
    intro u
    funext a
    rw [LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single a]
    · change ρ g (u (a * f g)) = (Pi.single a (ρ g (u (a * f g))) : F → V) a
      rw [Pi.single_eq_same]
    · intro b _ hb
      exact Pi.single_eq_of_ne hb.symm _
    simp
  rw [character,e,map_sum]
  by_cases h : f g = 1
  · have r (i) : (R i).comp (L i) = ρ g := by
      ext u
      change ρ g ((Pi.single i u : F → V) (i * f g)) = _
      rw [h,mul_one,Pi.single_eq_same]
    simp only [trace_comp_comm' (R _) (L _),r,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Nat.card_eq_fintype_card,ite_eq_left h,character]
  have r (i) : (R i).comp (L i) = 0 := by
    ext u
    change ρ g ((Pi.single i u : F → V) (i * f g)) = 0
    rw [Pi.single_eq_of_ne (show i * f g ≠ i by simpa using h),map_zero]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i _
  rw [trace_comp_comm',r,map_zero]

theorem compare (h : (ρ g).charpoly = (τ g).charpoly) :
    (regularTwist f ρ g).charpoly = (regularTwist f τ g).charpoly := by
  classical
  apply charpoly_of_powers
  intro n
  rw [← map_pow,← map_pow]
  change character _ _ = character _ _
  rw [trace,trace,character,character,map_pow ρ,map_pow τ,powers_of_charpoly h]

theorem pure (h : PureAt ρ g) : PureAt (regularTwist f ρ) g := by
  intro z hz
  let d := Nat.card F
  have pos : 0 < d := Nat.card_pos
  have ev := (End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)
  obtain ⟨u,hu⟩ := ev.exists_hasEigenvector
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu.2
  have e := congrFun (hu.pow_apply d) x
  rw [← map_pow] at e
  change ρ (g ^ d) (u (x * f (g ^ d))) = (z ^ d) • u x at e
  rw [map_pow f,show f g ^ d = 1 from pow_card_eq_one',mul_one] at e
  have hz' : End.HasEigenvector (ρ (g ^ d)) (z ^ d) (u x) :=
    ⟨End.mem_eigenspace_iff.mpr e,hx⟩
  have k := h.pow pos (z ^ d) ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (End.hasEigenvalue_of_hasEigenvector hz')))
  rw [norm_pow] at k
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').mp k

end regularTwist

end CatLib.Frobenius.External.Companion
