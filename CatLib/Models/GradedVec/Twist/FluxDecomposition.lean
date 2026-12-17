/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:20:25 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ConjugationRepresentation

/-! # Decomposing a right representation into flux spaces

The complete family p_a identifies M with ∏_a M p_a. Under this
identification right multiplication by E(a,x) is a single-coordinate map.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open GradedVec MulOpposite
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω}
  {V : Type u} [AddCommGroup V] [Module k V] (ρ : RightRepresentation h n V)
local notation "E" => basis h n
local notation "A" => (fun d => unop (ρ d))

/-- The projection M → M p_a is right multiplication by p_a. -/
def projectFlux (a : G) : V →ₗ[k] flux ρ a := (A (E (a,1))).codRestrict _ (fun v => by
  change A (E (a,1)) (A (E (a,1)) v) = A (E (a,1)) v
  have idem := congrArg (fun d => A d v) ((projections h n).idem a).eq
  simpa only [map_mul,unop_mul,Module.End.mul_apply] using idem)

/-- A homogeneous vector in degree a has zero projection to every other degree. -/
theorem projectFlux_homogeneous {a : G} (v : flux ρ a) (b : G) :
    (projectFlux ρ b v.val).val = if a=b then v.val else 0 := by
  have fixed : A (E (a,1)) v.val = v.val := v.property
  change A (E (b,1)) v.val = _
  calc
    _ = A (E (b,1)) (A (E (a,1)) v.val) := congrArg (A (E (b,1))) fixed.symm
    _ = A (E (a,1) * E (b,1)) v.val := by simp only [map_mul,unop_mul,Module.End.mul_apply]
    _ = _ := by
      rw [projection_mul_basis]
      by_cases e : a=b
      · subst b
        simpa using fixed
      · simp [e]

/-- The flux decomposition M ≃ ∏_a M p_a, with inverse given by summation. -/
def fluxDecomposition : V ≃ₗ[k] (∀ a : G, flux ρ a) where
  toLinearMap := LinearMap.pi (projectFlux ρ)
  invFun w := ∑ a, (w a).val
  left_inv := sum_flux ρ
  right_inv w := by
    funext b
    apply Subtype.ext
    change (projectFlux ρ b (∑ a, (w a).val)).val = _
    simp only [map_sum,Submodule.coe_sum,projectFlux_homogeneous,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]

/-- In flux coordinates, E(a,x) acts as ι_b r_x π_a for ax = xb. -/
theorem fluxDecomposition_basis {a b : G} (x : G) (p : a*x=x*b) (v : V) :
    fluxDecomposition ρ (A (E (a,x)) v) =
      Pi.single b (fluxTransport ρ x p (fluxDecomposition ρ v a)) := by
  let w := fluxTransport ρ x p (projectFlux ρ a v)
  have val : w.val = A (E (a,x)) v := by
    change (fluxTransport ρ x p (projectFlux ρ a v)).val = _
    rw [fluxTransport_apply]
    change A (E (a,x)) (A (E (a,1)) v) = _
    have eq : E (a,1)*E (a,x) = E (a,x) := by simp [projection_mul_basis]
    simpa only [map_mul,unop_mul,Module.End.mul_apply] using congrArg (fun d => A d v) eq
  rw [← val]
  funext c
  apply Subtype.ext
  change (projectFlux ρ c w.val).val = ((Pi.single b w : ∀ i : G, flux ρ i) c).val
  rw [projectFlux_homogeneous]
  by_cases e : b=c
  · subst c
    simp
  · simp [e]

end CatLib.TwistedDouble
