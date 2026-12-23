/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:56:42 +08:00
-/
module

public import CatLib.HopfAlgebra.PointedCoradical
public import Mathlib.Algebra.Group.Submonoid.Membership

/-! # First coradical bounds from generators of the dual algebra -/

@[expose] public section
noncomputable section
namespace CatLib.CoradicalGenerators
open WithConv Module
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k B Γ ι : Type*} [Field k] [AddCommGroup B] [Module k B] [Coalgebra k B] [Monoid Γ]
local notation "D" => WithConv (B →ₗ[k] k)

/-- A family of toral elements and normalizing radical generators of the dual. -/
structure Presentation (k B Γ ι : Type*) [Field k] [AddCommGroup B] [Module k B]
    [Coalgebra k B] [Monoid Γ] where
  torus : Γ →* WithConv (B →ₗ[k] k)
  root : ι → WithConv (B →ₗ[k] k)
  normal : ∀ i g, ∃ c : k, root i * torus g = c • (torus g * root i)
  radical : ∀ i, root i ∈ Ring.jacobson (WithConv (B →ₗ[k] k))
  generate : Algebra.adjoin k (Set.range torus ∪ Set.range root) = ⊤

variable (p : Presentation k B Γ ι)

def coordinate (v : Γ × Option ι) : D :=
  p.torus v.1 * v.2.elim 1 p.root

theorem detects {x : B} (hx : x ∈ coalgebraCoradicalFiltration k B 1)
    (h : ∀ v, (coordinate p v).ofConv x = 0) : x = 0 := by
  have test (y : D) (hy : y ∈ Submonoid.closure (Set.range p.torus ∪ Set.range p.root)) :
      ∀ g, (p.torus g * y).ofConv x = 0 ∧ ∀ i, (p.torus g * p.root i * y).ofConv x = 0 := by
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro g
      exact ⟨h (g,none),fun i => by rw [mul_one]; exact h (g,some i)⟩
    | mul_left z hz y _ ih =>
      intro g
      rcases hz with ⟨a,rfl⟩|⟨j,rfl⟩
      · constructor
        · rw [← mul_assoc,← map_mul]; exact (ih _).1
        · intro i
          obtain ⟨c,hc⟩ := p.normal i a
          rw [← mul_assoc,mul_assoc (p.torus g),hc,mul_smul_comm,← mul_assoc,← map_mul,
            smul_mul_assoc,ofConv_smul,LinearMap.smul_apply,(ih _).2,smul_zero]
      · constructor
        · rw [← mul_assoc]; exact (ih _).2 j
        · intro i
          apply (mem_coalgebraCoradicalFiltration k B 1 x).mp hx
          rw [Submodule.pow_succ,Submodule.pow_one]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (p.radical i))
            (Ideal.mul_mem_right _ _ (p.radical j))
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  have hf : toConv f ∈ (Algebra.adjoin k (Set.range p.torus ∪ Set.range p.root)).toSubmodule := by
    rw [p.generate]; trivial
  rw [Algebra.adjoin_eq_span] at hf
  change (toConv f).ofConv x = 0
  generalize toConv f = a at hf ⊢
  induction hf using Submodule.span_induction with
  | mem a ha => simpa using (test a ha 1).1
  | zero => rfl
  | add _ _ _ _ a b => rw [ofConv_add,LinearMap.add_apply,a,b,add_zero]
  | smul _ _ _ a => rw [ofConv_smul,LinearMap.smul_apply,a,smul_zero]

include p in
theorem dimension [Fintype Γ] [Fintype ι] :
    finrank k (coalgebraCoradicalFiltration k B 1) ≤ Fintype.card Γ * (Fintype.card ι + 1) := by
  let F : coalgebraCoradicalFiltration k B 1 →ₗ[k] (Γ × Option ι → k) :=
    LinearMap.pi fun v => (coordinate p v).ofConv.comp (Submodule.subtype _)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (detects p x.property (fun v => congrFun hx v))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem image_eq_span [FiniteDimensional k B] [Finite Γ] [Finite ι]
    {V : Type*} [AddCommGroup V] [Module k V] (a : B →ₗ[k] V)
    (v : Γ × Option ι → V) (h : LinearIndependent k v)
    (mem : ∀ i, v i ∈ (coalgebraCoradicalFiltration k B 1).map a)
    (q : Presentation k B Γ ι) :
    (coalgebraCoradicalFiltration k B 1).map a = Submodule.span k (Set.range v) := by
  let := Fintype.ofFinite Γ
  let := Fintype.ofFinite ι
  symm
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i))
  rw [finrank_span_eq_card h,Fintype.card_prod,Fintype.card_option]
  exact (Submodule.finrank_map_le _ _).trans (dimension q)

end CatLib.CoradicalGenerators
