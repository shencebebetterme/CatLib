/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:23:37 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Complete reducibility is unchanged by extension of the matrix entries

The trace criterion is a family of linear implications on finite combinations
of group elements. To extend the coefficients we apply every linear functional
of the larger field over the smaller field. No bound on the image is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {K k G I V W : Type*} [Field K] [Field k] [Monoid G] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module k W]

theorem matrix_test [CharZero K] (ρ : Representation K G V) (b : Basis I K V) :
    ρ.IsSemisimpleRepresentation ↔
    ∀ (s : Finset G) (a : G → K),
      (∀ g : G, ∑ h ∈ s, a h * LinearMap.trace K V (ρ (g * h)) = 0) →
        ∀ i j : I, ∑ h ∈ s, a h * LinearMap.toMatrix b b (ρ h) i j = 0 := by
  let : FiniteDimensional K V := Module.Finite.of_basis b
  have tr (s : Finset G) (a : G → K) (g : G) :
      LinearMap.trace K V (ρ g * ∑ h ∈ s, a h • ρ h) =
        ∑ h ∈ s, a h * LinearMap.trace K V (ρ (g * h)) := by
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,map_mul]
  have mat (s : Finset G) (a : G → K) (i j : I) :
      LinearMap.toMatrix b b (∑ h ∈ s, a h • ρ h) i j =
        ∑ h ∈ s, a h * LinearMap.toMatrix b b (ρ h) i j := by
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [semisimple_iff_trace_separates]
  constructor
  · intro sep s a van i j
    rw [← mat]
    have inc : ∑ h ∈ s, a h • ρ h ∈ Submodule.span K (Set.range ρ) :=
      Submodule.sum_mem _ fun h _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    have e : (∑ h ∈ s, a h • ρ h) = 0 := by
      apply sep _ inc
      intro Y hy
      induction hy using Submodule.span_induction with
      | mem _ h => obtain ⟨g,rfl⟩ := h; rw [tr,van]
      | zero => rw [zero_mul,map_zero]
      | add _ _ _ _ hx hy => rw [add_mul,map_add,hx,hy,add_zero]
      | smul _ _ _ hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]
    rw [e,map_zero,Matrix.zero_apply]
  intro test X hx van
  obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  unfold Finsupp.sum at *
  apply (LinearMap.toMatrix b b).injective
  rw [map_zero]
  ext i j
  rw [Matrix.zero_apply,mat]
  exact test _ a (fun g => (tr _ _ _).symm.trans
    (van (ρ g) (Submodule.subset_span (Set.mem_range_self g)))) i j

theorem matrix_base_change [CharZero K] [CharZero k] (φ : K →+* k)
    (ρ : Representation K G V) (σ : Representation k G W)
    (b : Basis I K V) (c : Basis I k W)
    (e : ∀ g i j, LinearMap.toMatrix c c (σ g) i j = φ (LinearMap.toMatrix b b (ρ g) i j)) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation := by
  let : Algebra K k := φ.toAlgebra
  have t (g : G) : LinearMap.trace k W (σ g) = φ (LinearMap.trace K V (ρ g)) := by
    rw [LinearMap.trace_eq_matrix_trace k c,LinearMap.trace_eq_matrix_trace K b]
    simp only [Matrix.trace,Matrix.diag_apply,e,map_sum]
  rw [matrix_test ρ b,matrix_test σ c]
  constructor
  · intro test s a van i j
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    have lin (x : k) (y : K) : f (x * φ y) = f x * y := by
      rw [mul_comm,← show y • x = φ y * x from Algebra.smul_def _ _,map_smul,smul_eq_mul,mul_comm]
    simp only [map_sum,e,lin]
    apply test s (fun g => f (a g))
    intro g
    simpa only [map_sum,t,lin,map_zero] using congrArg f (van g)
  intro test s a van i j
  apply φ.injective
  rw [map_zero]
  have z (g : G) : ∑ h ∈ s, φ (a h) * LinearMap.trace k W (σ (g * h)) = 0 := by
    simpa only [map_sum,t,map_mul φ,map_zero] using congrArg φ (van g)
  simpa only [map_sum,map_mul,e] using test s (fun g => φ (a g)) z i j

end CatLib.Frobenius.Fields
