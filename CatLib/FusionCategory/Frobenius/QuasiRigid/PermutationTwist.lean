/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:43:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularTwist

/-! # Cohomological tests with finite permutation representations

A characteristic polynomial and purity on a Frobenius class determine the same data after twisting by a finite permutation representation. We will use both the regular action and the action on cosets of a cyclic subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

open Module LinearMap Filter Topology
variable {G F V X : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V] [MulAction F X]

variable (X) in
def permutationTwist (f : G →* F) (ρ : Representation ℂ G V) :
    Representation ℂ G (X → V) where
  toFun g := LinearMap.pi fun a => (ρ g).comp (LinearMap.proj ((f g)⁻¹ • a))
  map_one' := by
    ext u a
    change ρ 1 (u ((f 1)⁻¹ • a)) = u a
    rw [map_one ρ,map_one,inv_one,one_smul,End.one_apply]
  map_mul' g h := by
    ext u a
    change ρ (g*h) (u ((f (g*h))⁻¹ • a)) = ρ g (ρ h (u ((f h)⁻¹ • ((f g)⁻¹ • a))))
    rw [map_mul ρ,map_mul,End.mul_apply,mul_inv_rev,mul_smul]

namespace permutationTwist
variable (X) (f : G →* F) {ρ τ : Representation ℂ G V} {g : G}

theorem trivial (h : ρ g = 1) (k : f g = 1) : permutationTwist X f ρ g = 1 := by
  ext u i
  change ρ g (u ((f g)⁻¹ • i)) = u i
  rw [h,k,inv_one,one_smul,End.one_apply]

private def shift (a : F) : End ℂ V →ₗ[ℂ] End ℂ (X → V) where
  toFun T := LinearMap.pi fun i => T.comp (LinearMap.proj (a⁻¹ • i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cont [TopologicalSpace G] [IsTopologicalGroup G] {K : Type} [NormedField K]
    {κ : ℂ →+* K} (c : PlaceContinuous κ ρ) (o : IsOpen (f.ker : Set G)) :
    PlaceContinuous κ (permutationTwist X f ρ) := by
  intro l
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((c.map (shift X (f x)) l).continuousAt (x := x)).congr
  have a : x ∈ (fun y => x⁻¹*y) ⁻¹' (f.ker : Set G) := by
    change x⁻¹*x ∈ f.ker
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [(o.preimage (continuous_const.mul continuous_id)).mem_nhds a] with y hy
  have eq : f (x⁻¹*y) = 1 := hy
  rw [map_mul,map_inv,inv_mul_eq_one] at eq
  rw [eq]
  rfl

variable [Finite F] [Finite X] [FiniteDimensional ℂ V]

omit [Finite F] in
theorem compareTrace (h : character ρ g = character τ g) :
    character (permutationTwist X f ρ) g = character (permutationTwist X f τ) g := by
  let := Fintype.ofFinite X
  let L (i : X) := single ℂ (fun _ : X => V) i
  let R (σ : Representation ℂ G V) (i : X) : (X → V) →ₗ[ℂ] V :=
    (σ g).comp (proj ((f g)⁻¹ • i))
  have e (σ) : permutationTwist X f σ g = ∑ i, (L i).comp (R σ i) := by
    apply LinearMap.ext
    intro u
    funext a
    rw [LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single a]
    · change σ g (u ((f g)⁻¹ • a)) = (Pi.single a (σ g (u ((f g)⁻¹ • a))) : X → V) a
      rw [Pi.single_eq_same]
    · intro b _ hb
      exact Pi.single_eq_of_ne hb.symm _
    simp
  rw [character,character,e,e,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm',trace_comp_comm' (R τ i)]
  by_cases k : (f g)⁻¹ • i = i
  · have r (σ) : (R σ i).comp (L i) = σ g := by
      ext u
      change σ g ((Pi.single i u : X → V) ((f g)⁻¹ • i)) = _
      rw [k,Pi.single_eq_same]
    rw [r,r]
    exact h
  have r (σ) : (R σ i).comp (L i) = 0 := by
    ext u
    change σ g ((Pi.single i u : X → V) ((f g)⁻¹ • i)) = 0
    rw [Pi.single_eq_of_ne k,map_zero]
  rw [r,r]

omit [Finite F] in
theorem compare (h : (ρ g).charpoly = (τ g).charpoly) :
    (permutationTwist X f ρ g).charpoly = (permutationTwist X f τ g).charpoly := by
  apply charpoly_of_powers
  intro n
  rw [← map_pow,← map_pow]
  apply compareTrace
  rw [character,character,map_pow ρ,map_pow τ,powers_of_charpoly h]

theorem pure (h : PureAt ρ g) : PureAt (permutationTwist X f ρ) g := by
  intro z hz
  let d := Nat.card F
  have pos : 0 < d := Nat.card_pos
  have ev := (End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)
  obtain ⟨u,hu⟩ := ev.exists_hasEigenvector
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu.2
  have e := congrFun (hu.pow_apply d) x
  rw [← map_pow] at e
  change ρ (g ^ d) (u ((f (g ^ d))⁻¹ • x)) = (z ^ d) • u x at e
  rw [map_pow f,show f g ^ d = 1 from pow_card_eq_one',inv_one,one_smul] at e
  have hz' : End.HasEigenvector (ρ (g ^ d)) (z ^ d) (u x) :=
    ⟨End.mem_eigenspace_iff.mpr e,hx⟩
  have k := h.pow pos (z ^ d) ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (End.hasEigenvalue_of_hasEigenvector hz')))
  rw [norm_pow] at k
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) pos.ne').mp k

end permutationTwist

end CatLib.Frobenius.External.Companion
