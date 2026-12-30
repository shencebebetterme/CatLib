/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:20:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimensionVerma
public import CatLib.HopfAlgebra.Quantum.HighestExistenceGeneric
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest
public import CatLib.HopfAlgebra.Quantum.Balanced

/-! # Specialization of the finite type highest-weight coefficient

The integral coefficient has integral weight even at a singular parameter.
The generic simple quotient bounds the degree of the lowering words that
have any nonzero translates of this coefficient after specialization.
-/

noncomputable section
namespace CatLib.QuantumGroup.Lusztig

set_option backward.isDefEq.respectTransparency false
universe v
variable {k ι : Type v} [Field k] (D : Datum k ι)

private theorem coefficient_binomial (a : ι → ℤ) (f : Specialized D →ₗ[k] k)
    (hk : ∀ u i, f (u * specialize D (torus D i)) = weight (D.param i) (a i) * f u)
    (hb : ∀ u i t, f (u * toralBinomial D i (-a i) (t+1)) = 0)
    (u : Specialized D) (i : ι) (c : ℤ) (n t : ℕ) (h : a i + c = n) :
    f (u * toralBinomial D i c t) = quantumChoose (D.param i) n t * f u := by
  have hi (u : Specialized D) : f (u * specialize D (torusInv D i)) = weight (D.param i) (-a i) * f u := by
    have he : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
      (generator_relations D).inv_left i
    apply mul_left_cancel₀ (show weight (D.param i) (a i) ≠ 0 from Units.ne_zero _)
    rw [← hk, mul_assoc, he, mul_one, ← mul_assoc, ← weight_add, add_neg_cancel,
      weight_zero, one_mul]
  induction n generalizing u c t with
  | zero =>
    cases t with
    | zero => simp
    | succ t => rw [show c = -a i by omega, hb, quantumChoose_eq_zero _ (Nat.succ_pos _), zero_mul]
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      have hn : a i + (c-1) = n := by omega
      rw [← sub_add_cancel c 1, toralBinomial_step, mul_add, mul_smul_comm, mul_smul_comm,
        map_add, map_smul, map_smul, ← mul_assoc, ih u _ _ hn, ih (u * _) _ _ hn, hi,
        smul_eq_mul, smul_eq_mul, quantumChoose_succ_flip, add_mul, mul_assoc, mul_assoc,
        mul_left_comm (quantumChoose _ _ _), ← mul_assoc _ (weight _ _), ← weight_add,
        show (t : ℤ) - (c-1) + -a i = -((n : ℤ) - t) by omega]

/-- The specialized highest coefficient is nonzero, has the full Cartan character,
and kills every translate of sufficiently long products of lowering divided powers. -/
public theorem exists_highestCoefficient [Fintype ι] (hc : D.toCartanDatum.IsFiniteType)
    (a : ι → ℕ) :
    ∃ f : Specialized D →ₗ[k] k, f 1 = 1 ∧
      (∀ u i, f (u * specialize D (torus D i)) = weight (D.param i) (a i) * f u) ∧
      (∀ u i n, f (u * dp D .pos i (n+1)) = 0) ∧
      (∀ u i c (n t : ℕ), (a i : ℤ) + c = n →
        f (u * toralBinomial D i c t) = quantumChoose (D.param i) n t * f u) ∧
      (∀ i n, a i < n → ∀ u, f (u * dp D .neg i n) = 0) ∧
      ∃ N : ℕ, ∀ w : List (ι × ℕ), N < (w.map Prod.snd).sum →
        ∀ u, f (u * (w.map (fun p => dp D .neg p.1 p.2)).prod) = 0 := by
  obtain ⟨f,h1,hk,_,he,_,_,hb,_,transfer⟩ :=
    exists_vermaCoefficient_transfer D (fun i => (a i : ℤ))
  obtain ⟨N,hN⟩ := generic_vac_long D a hc
  refine ⟨f,h1,hk,he,coefficient_binomial D _ f hk hb,?_,N,?_⟩
  · intro i n h
    exact transfer (power D .neg i n) (generic_vac_excess D a i n h)
  · intro w hw
    let r := (w.map (fun p => power D .neg p.1 p.2)).prod
    have g : r.val = (w.map (fun p => divided D .neg p.1 p.2)).prod := by
      change (integral D).val r = _
      unfold r
      rw [map_list_prod,List.map_map]
      rfl
    have h : specialize D r = (w.map (fun p => dp D .neg p.1 p.2)).prod := by
      unfold r
      rw [map_list_prod,List.map_map]
      rfl
    rw [← h]
    apply transfer
    intro u
    rw [g]
    exact hN w hw u

end CatLib.QuantumGroup.Lusztig
