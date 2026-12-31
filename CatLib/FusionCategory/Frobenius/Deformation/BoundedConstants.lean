/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:06:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TraceTower

/-! # A finite lattice contains only finitely many algebraic constants

A finite submodule of an extension field need not be a subring.
Adjoin finitely many integral generators of the span of its constants,
then distinguish all constants in one finite quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Module IsLocalRing
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) K]

theorem constant_order {x : K} (a : IsIntegral (ZMod ℓ) x) (n : x ≠ 0) :
    IsOfFinOrder x := by
  let A := Algebra.adjoin (ZMod ℓ) {x}
  have : Module.Finite (ZMod ℓ) A := Algebra.finite_adjoin_simple_of_isIntegral a
  have : Finite A := Module.finite_of_finite (ZMod ℓ)
  have f : (range (fun m : ℕ => x ^ m)).Finite :=
    (Set.finite_coe_iff.mp (inferInstance : Finite A)).subset
      (range_subset_iff.mpr fun m => pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i,j,b,w⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun m : ℕ => x^m) (fun m => mem_range_self m) f
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j-i,Nat.sub_pos_of_lt b,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i n)
  rw [← pow_add,Nat.add_sub_of_le b.le,mul_one,w]

omit [IsLocalRing R] in
theorem constant_integral {x : K} (a : IsIntegral (ZMod ℓ) x) : IsIntegral R x := by
  by_cases h : x = 0
  · rw [h]; exact isIntegral_zero
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (constant_order a h)
  exact IsIntegral.of_pow p (e.symm ▸ isIntegral_one)

omit [IsLocalRing R] in
theorem mul_ideal_top {A : Type} [CommRing A] [Algebra R A] {I : Ideal R}
    {x : A} (h : x ∈ I • (⊤ : Submodule R A)) (y : A) :
    x*y ∈ I • (⊤ : Submodule R A) := by
  refine Submodule.smul_induction_on
    (p := fun x => x*y ∈ I • (⊤ : Submodule R A)) h ?_ ?_
  · intro r u a _
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul u Submodule.mem_top
  intro a b v w
  rw [add_mul]
  exact Submodule.add_mem _ v w

variable [IsNoetherianRing R] [Finite (ResidueField R)]

theorem constants_in_algebra (A : Subalgebra R K) [Module.Finite R A]
    (S : Set K) (a : S ⊆ A) (h : ∀ x ∈ S, IsIntegral (ZMod ℓ) x) : S.Finite := by
  obtain ⟨n,t⟩ : ∃ n : ℕ, (1 : A) ∉ maximalIdeal R ^ n • (⊤ : Submodule R A) := by
    by_contra! d
    have w := (Submodule.mem_iInf _).mpr d
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Submodule.mem_bot] at w
    exact one_ne_zero w
  let N := maximalIdeal R ^ n • (⊤ : Submodule R A)
  have := quotient_finite (R := R) (n := n) le_rfl
  have : Finite (A ⧸ N) :=
    Submodule.finite_quotient_smul _ (IsNoetherian.noetherian (⊤ : Submodule R A))
  let i : S → A := fun x => ⟨x,a x.property⟩
  apply finite_coe_iff.mp
  refine Finite.of_injective (fun x => (Submodule.Quotient.mk (i x) : A ⧸ N)) ?_
  intro x y e
  have k := (Submodule.Quotient.eq N).mp e
  by_contra l
  obtain ⟨m,p,w⟩ := isOfFinOrder_iff_pow_eq_one.mp (constant_order
    ((h _ x.property).sub (h _ y.property)) (sub_ne_zero.mpr (fun v => l (Subtype.ext v))))
  have u : (i x - i y)^m = 1 := Subtype.ext (by simpa [i] using w)
  apply t
  rw [← u,← Nat.succ_pred_eq_of_pos p,pow_succ']
  exact mul_ideal_top k _

theorem constants_in_lattice (M : Submodule R K) (v : M.FG)
    (S : Set K) (a : S ⊆ M) (h : ∀ x ∈ S, IsIntegral (ZMod ℓ) x) : S.Finite := by
  obtain ⟨F,f,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (v.of_le (Submodule.span_le.mpr a))
  let A := Algebra.adjoin R (F : Set K)
  have : Module.Finite R A := Algebra.finite_adjoin_of_finite_of_isIntegral F.finite_toSet
    (fun x hx => constant_integral (h x (f hx)))
  have t : Submodule.span R S ≤ A.toSubmodule := by
    rw [e]
    exact Submodule.span_le.mpr Algebra.subset_adjoin
  exact constants_in_algebra A S (fun _ u => t (Submodule.subset_span u)) h

theorem Bounded.closed_constants {G : Type} [TopologicalSpace G] {f : G → K}
    (b : Bounded R f) : IsClosed {x | IsIntegral (ZMod ℓ) (f x)} := by
  have c := b.closed
  obtain ⟨M,v,h,_⟩ := b
  let S : Set K := {y | y ∈ M ∧ IsIntegral (ZMod ℓ) y}
  have t := constants_in_lattice M v S (fun _ u => u.1) (ℓ := ℓ) (fun _ u => u.2)
  convert t.isClosed_biUnion (f := fun d => {x | f x = d}) (fun d _ => c d) using 1
  ext x
  simp [S,h]

end CatLib.Frobenius.Deformation
