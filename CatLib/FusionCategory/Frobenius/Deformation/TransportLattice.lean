/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:18:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.DominatingBasis

/-! # A finite invariant lattice for the Weil semigroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K V I : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype I]
variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
    {L : MRep G D R} {ρ : Representation K G V}
    [IsNoetherianRing R]

def representationSpan (R : Type) [CommRing R] [Algebra R (End K V)]
    (ρ : Representation K G V) : Submodule R (End K V) :=
  Submodule.span R (range ρ)

theorem Coefficients.fg [Algebra R (End K V)] [IsScalarTower R K (End K V)] (c : Coefficients (scalar (algebraMap R K) L) ρ) :
    (representationSpan R ρ).FG := by
  obtain ⟨f,a⟩ := c
  let q : Matrix D D R →ₗ[R] End K V :=
    (f.restrictScalars R).comp (Algebra.linearMap R K).mapMatrix
  refine ((Module.Finite.fg_top (R := R)).map q).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨g,rfl⟩
  exact ⟨L g,trivial,a g⟩

variable [Module R V] [IsScalarTower R K V]

theorem Coefficients.lattice (c : Coefficients (scalar (algebraMap R K) L) ρ)
    (e : Basis I K V) {T : End K V} (a : IsIntegral R T)
    (b : ∀ g, ∃ h, T * ρ g = ρ h * T) :
    ∃ M : Submodule R V, M.FG ∧ (∀ i, e i ∈ M) ∧
      (∀ g, ∀ v ∈ M, ρ g v ∈ M) ∧ ∀ v ∈ M, T v ∈ M := by
  let U := representationSpan R ρ * (Algebra.adjoin R {T}).toSubmodule
  have fu : U.FG := c.fg.mul a.fg_adjoin_singleton
  let q := fun i => (LinearMap.applyₗ (e i) : End K V →ₗ[K] V).restrictScalars R
  let P := ⨆ i, U.map (q i)
  have fp : P.FG := Submodule.fg_iSup _ fun i => fu.map _
  let S := {v | ∃ (g : G) (n : ℕ) (i : I), (ρ g * T ^ n) (e i) = v}
  let M := Submodule.span R S
  have l : M ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,n,i,rfl⟩
    refine le_iSup (fun i => U.map (q i)) i ?_
    exact ⟨ρ g * T^n,Submodule.mul_mem_mul (Submodule.subset_span (mem_range_self g))
      ((Algebra.adjoin R {T}).pow_mem (Algebra.subset_adjoin (mem_singleton T)) n),rfl⟩
  have stable (A : End K V) (a : ∀ x ∈ S, A x ∈ S) : ∀ x ∈ M, A x ∈ M :=
    fun x h => Submodule.span_induction
      (p := fun y _ => A y ∈ M) (fun y e => Submodule.subset_span (a _ e))
      (by rw [map_zero];exact M.zero_mem)
      (fun x y _ _ hx hy => by rw [map_add];exact M.add_mem hx hy)
      (fun c y _ hy => by rw [← algebraMap_smul K c y,map_smul,algebraMap_smul];exact M.smul_mem _ hy)
      h
  refine ⟨M,fp.of_le l,fun i => Submodule.subset_span ⟨1,0,i,by simp⟩,fun g => stable _ ?_,
    stable _ ?_⟩
  · rintro _ ⟨x,n,i,rfl⟩
    exact ⟨g*x,n,i,by rw [map_mul,mul_assoc,Module.End.mul_apply]⟩
  rintro _ ⟨x,n,i,rfl⟩
  obtain ⟨z,t⟩ := b x
  exact ⟨z,n+1,i,by rw [pow_succ',← mul_assoc,← t,mul_assoc,Module.End.mul_apply]⟩

end CatLib.Frobenius.Deformation
