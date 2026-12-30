/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:44:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusProjection
public import CatLib.HopfAlgebra.Representation.Laws

/-! # Interchanging a Frobenius pullback with a reduced module

The coproduct and opposite coproduct agree after applying a representation
with toral period ℓ on the first leg and a Frobenius pullback on the second.
This argument applies to arbitrary modules, without a simplicity condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset TensorProduct Hopf Coalgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "S" => Specialized D
local notation "Fr" => frobeniusProjection D odd hl hp
local notation "U₀" => UniversalEnvelopingAlgebra k (quotientLie D)

theorem frobeniusProjection_torusInv (i : ι) : Fr (specialize D (torusInv D i)) = 1 := by
  rw [frobeniusProjection_apply, reduce_one_torusInv, map_one]

theorem frobeniusTensor_comm {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (ρ : S →ₐ[k] A) (σ : U₀ →ₐ[k] B) (hρ : ∀ i, ρ (specialize D (torus D i)) ^ l = 1)
    (x : S) :
    Algebra.TensorProduct.map ρ (σ.comp (Fr).toAlgHom) (comul x) =
      Algebra.TensorProduct.comm k B A
        (Algebra.TensorProduct.map (σ.comp (Fr).toAlgHom) ρ (comul x)) := by
  let τ := σ.comp (Fr).toAlgHom
  have t (i : ι) : τ (specialize D (torus D i)) = 1 := by
    change σ (Fr (specialize D (torus D i))) = 1
    rw [frobeniusProjection_torus, map_one]
  have ti (i : ι) : τ (specialize D (torusInv D i)) = 1 := by
    change σ (Fr (specialize D (torusInv D i))) = 1
    rw [frobeniusProjection_torusInv, map_one]
  have v (s : Half) (i : ι) (n : ℕ) (hn : ¬ l ∣ n) : τ (dp D s i n) = 0 := by
    change σ (Fr (dp D s i n)) = 0
    rw [frobeniusProjection_dp, ite_eq_right hn, map_zero]
  have hρi (i : ι) : ρ (specialize D (torusInv D i)) ^ l = 1 := by
    have h₁ : specialize D (torus D i) * specialize D (torusInv D i) = 1 :=
      (generator_relations D).inv_right i
    have h₂ : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
      (generator_relations D).inv_left i
    have e : Commute (specialize D (torus D i)) (specialize D (torusInv D i)) :=
      h₁.trans h₂.symm
    have u := congrArg ρ (e.mul_pow l)
    rw [h₁, one_pow, map_one, map_mul, map_pow, map_pow, hρ, one_mul] at u
    exact u.symm
  let f := Algebra.TensorProduct.map ρ τ
  let g := Algebra.TensorProduct.map τ ρ
  let c := Algebra.TensorProduct.comm k B A
  suffices f.comp (specializedCoproduct D) = c.toAlgHom.comp (g.comp (specializedCoproduct D))
    from AlgHom.congr_fun this x
  apply specialized_hom_ext D
  · intro s i n
    change f (specializedCoproduct D (dp D s i n)) = c (g (specializedCoproduct D (dp D s i n)))
    cases s <;> first | rw [coproduct_pos] | rw [coproduct_neg]
    all_goals
      rw [map_sum, map_sum, map_sum]
      conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
      refine sum_congr rfl fun p _ => ?_
      simp only [f, g, c, map_smul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
        Prod.swap, map_mul, map_pow, t, ti, one_pow, one_mul, neg_mul, mul_comm (p.2 : ℤ)]
      by_cases h : l ∣ p.2
      · obtain ⟨m,e⟩ := h
        simp only [e, pow_mul, hρ, hρi, one_pow, one_mul]
      · simp [v _ i p.2 h]
  · intro i
    change f (specializedCoproduct D (specialize D (torus D i))) =
      c (g (specializedCoproduct D (specialize D (torus D i))))
    rw [specializedCoproduct_torus]
    simp [f,g,c]
  · intro i
    change f (specializedCoproduct D (specialize D (torusInv D i))) =
      c (g (specializedCoproduct D (specialize D (torusInv D i))))
    rw [specializedCoproduct_torusInv]
    simp [f,g,c]

/-- The same vector-space isomorphism identifies both tensor conventions
after composing one of them with the flip. -/
theorem frobeniusTensor_flip {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : S →ₐ[k] Module.End k V) (σ : U₀ →ₐ[k] Module.End k W)
    (hρ : ∀ i, ρ (specialize D (torus D i)) ^ l = 1) :
    IsRepHom (tensorRep ρ (σ.comp (Fr).toAlgHom)) (tensorRep (σ.comp (Fr).toAlgHom) ρ)
      (TensorProduct.comm k V W).toLinearMap := by
  intro x
  rw [tensorRep_apply, tensorRep_apply, frobeniusTensor_comm D odd hl hp ρ σ hρ]
  generalize Algebra.TensorProduct.map (σ.comp (Fr).toAlgHom) ρ (comul (R := k) x) = z
  induction z with
  | tmul a b =>
    ext v w
    simp [Module.endTensorEndAlgHom_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- Every dominant weight has a unique restricted part and a dominant quotient.
This statement only needs a positive integer period. -/
theorem existsUnique_restricted_weight (h : 0 < l) {x : ι → ℤ} (hx : 0 ≤ x) :
    ∃! p : (ι → ℤ) × (ι → ℤ), (∀ i, 0 ≤ p.1 i ∧ p.1 i < l) ∧
      0 ≤ p.2 ∧ x = p.1 + (l : ℤ) • p.2 := by
  have h' : 0 < (l : ℤ) := by exact_mod_cast h
  refine ⟨(fun i => x i % l, fun i => x i / l), ?_, ?_⟩
  · exact ⟨fun i => ⟨Int.emod_nonneg _ h'.ne', Int.emod_lt_of_pos _ h'⟩,
      fun i => Int.ediv_nonneg (hx i) h'.le, funext fun i => (Int.emod_add_mul_ediv (x i) l).symm⟩
  · rintro ⟨a,b⟩ ⟨ha,_,hxab⟩
    apply Prod.ext <;> funext i
    · change a i = x i % (l : ℤ)
      rw [hxab, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (ha i).1 (ha i).2]
    · change b i = x i / (l : ℤ)
      rw [hxab, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.add_mul_ediv_left _ _ h'.ne',
        Int.ediv_eq_zero_of_lt (ha i).1 (ha i).2, zero_add]

end CatLib.QuantumGroup.Lusztig
