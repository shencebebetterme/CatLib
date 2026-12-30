/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:20:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricRestriction

/-! # A trace criterion for descent through a quotient

If the character on a normal subgroup is the character of the trivial
action, semisimplification kills the subgroup. Before semisimplification
the trace is already constant on its cosets.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {K G V : Type} [Field K] [CharZero K] [Group G] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] {ρ : Representation K G V}

theorem trivial_of_constant_trace (ss : ρ.IsSemisimpleRepresentation)
    (tr : ∀ x, LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ 1)) (x : G) :
    ρ x = 1 := by
  apply sub_eq_zero.mp
  apply trace_separates_image ρ
  · apply Submodule.sub_mem _ (Submodule.subset_span (mem_range_self x))
    exact Submodule.subset_span ⟨1,map_one ρ⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    rw [mul_sub,mul_one,← map_mul,map_sub,tr (g*x),tr g,sub_self]
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ h k => rw [add_mul,map_add,h,k,add_zero]
  | smul a _ _ h => rw [smul_mul_assoc,map_smul,h,smul_zero]

theorem trivial_on_normal (ss : ρ.IsSemisimpleRepresentation) (N : Subgroup G) [N.Normal]
    (tr : ∀ x ∈ N, LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ 1)) :
    N ≤ ρ.ker := by
  intro x hx
  exact trivial_of_constant_trace (Boundary.normal_restriction ρ N ss)
    (fun a => tr a a.property) ⟨x,hx⟩

theorem trace_on_coset (N : Subgroup G) [N.Normal]
    (tr : ∀ x ∈ N, LinearMap.trace K V (ρ x) = LinearMap.trace K V (ρ 1))
    (x y : G) (hy : y ∈ N) : LinearMap.trace K V (ρ (x*y)) = LinearMap.trace K V (ρ x) := by
  obtain ⟨τ,ss,_,e⟩ := linear_semisimplification ρ
  have k : τ y = 1 := trivial_on_normal ss N (fun z hz => by rw [e,e,tr z hz]) hy
  rw [← e,← e x,map_mul,k,mul_one]

theorem matrix_trace_on_coset {n : Type} [Fintype n] [DecidableEq n]
    (M : G →* Matrix n n K) (N : Subgroup G) [N.Normal]
    (tr : ∀ x ∈ N, (M x).trace = (M 1).trace)
    (x y : G) (hy : y ∈ N) : (M (x*y)).trace = (M x).trace := by
  let b := Pi.basisFun K n
  let π : Representation K G (n → K) := (Matrix.toLinAlgEquiv b).toMonoidHom.comp M
  have eq (z : G) : LinearMap.trace K (n → K) (π z) = (M z).trace := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    change (LinearMap.toMatrix b b (Matrix.toLin b b (M z))).trace = _
    rw [LinearMap.toMatrix_toLin]
  rw [← eq,← eq]
  exact trace_on_coset N (fun _ hz => by rw [eq,eq,tr _ hz]) x y hy

end CatLib.Frobenius.External.Companion
