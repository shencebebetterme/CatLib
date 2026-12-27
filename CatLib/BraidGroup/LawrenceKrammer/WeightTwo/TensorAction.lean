/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:00 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Tensor
public import CatLib.HopfAlgebra.Quantum.SL2.VermaSubmodules

/-! # Faithful braiding on the level-two highest weight space of a Verma tensor power -/

@[expose] public section
noncomputable section

namespace CatLib.LawrenceKrammer.WeightTwo
open QuantumSL2Generator CatLib.QuantumSL2 CatLib.QuantumSL2.Verma Hopf ArtinBraid

variable {k : Type*} [Field k] {q s : kˣ} {n : ℕ}
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)
local instance : AddCommGroup (Tensor k n) := Module.addCommMonoidToAddCommGroup k

private theorem extract_letter {m : Fin n → ℕ} {b : ℕ} (hm : ∑ i, m i = b+1) :
    ∃ (i : Fin n) (m' : Fin n → ℕ), m = unitWord i + m' ∧ ∑ j, m' j = b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, m i ≠ 0 by omega)
  refine ⟨i, m - unitWord i, ?_⟩
  have he : m = unitWord i + (m - unitWord i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [unitWord]
      omega
    · simp [unitWord, h]
  refine ⟨he, ?_⟩
  rw [he] at hm
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hm
  have ho : ∑ j, unitWord i j = 1 := by simp [unitWord, Pi.single_apply]
  rw [ho] at hm
  omega

private theorem decompose_two {m : Fin n → ℕ} (hm : ∑ i, m i = 2) :
    ∃ i j, m = unitWord i + unitWord j := by
  obtain ⟨i, a, rfl, ha⟩ := extract_letter (b := 1) hm
  obtain ⟨j, b, rfl, hb⟩ := extract_letter (b := 0) ha
  have heb : b = 0 := funext fun t =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hb t (Finset.mem_univ t)
  exact ⟨i,j,by rw [heb, add_zero]⟩

/-- For any parameter with distinct nonnegative powers, the Cartan eigenspace of
eigenvalue sⁿ q⁻⁴ is exactly level two. -/
theorem mem_tensorLevel_iff (hp : Function.Injective (fun i : ℕ => Q ^ i))
    (x : Tensor k n) :
    x ∈ tensorLevel s n ↔ tensorPowerRep (Verma.rep q s) n (gen q K) x =
      (S ^ n * Q⁻¹ ^ 4) • x := by
  let ρ := tensorPowerRep (Verma.rep q s) n (gen q K)
  let a := S ^ n * Q⁻¹ ^ 4
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,rfl⟩ := hx
      exact K_second q s i j
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul c x _ hx => rw [map_smul, hx, smul_comm]
  · intro hx
    let b := Basis.piTensorProduct
      (fun _ : Fin n => Finsupp.basisSingleOne : Fin n → Module.Basis ℕ k (ℕ →₀ k))
    have hword (m : Fin n → ℕ) : b m = word k (m ∘ Fin.rev) := by
      simp [b, word, v]
    let w (m : Fin n → ℕ) := S ^ n * Q⁻¹ ^ (2 * ∑ i, (m ∘ Fin.rev) i)
    have he (m : Fin n → ℕ) : ρ (b m) = w m • b m := by
      rw [hword]
      exact K_word q s _
    have hc (m : Fin n → ℕ) : (b.repr x) m ≠ 0 → w m = a := by
      intro h
      have hc' : (b.repr (ρ x)) m = w m * (b.repr x) m := by
        suffices hh : (b.repr.toLinearMap.comp ρ).comp b.repr.symm.toLinearMap
            (b.repr x) m = w m * (b.repr x) m by simpa using hh
        have hall (f : (Fin n → ℕ) →₀ k) :
            b.repr (ρ (b.repr.symm f)) m = w m * f m := by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
          | single j r =>
            rw [show Finsupp.single j r = r • b.repr (b j) by simp,
              map_smul, LinearEquiv.symm_apply_apply, map_smul, he]
            by_cases hm : j = m <;> simp [hm, mul_comm]
        exact hall _
      rw [show ρ x = a • x from hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at hc'
      exact mul_right_cancel₀ h hc'.symm
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have ee := mul_left_cancel₀ (pow_ne_zero n s.ne_zero) (hc m (Finsupp.mem_support_iff.mp hm))
    rw [inv_pow, inv_pow, inv_inj] at ee
    have h2 := hp ee
    obtain ⟨i,j,hij⟩ := decompose_two (m := m ∘ Fin.rev) (by omega)
    rw [hword, hij]
    have hn : S⁻¹ ^ i.val * S⁻¹ ^ j.val ≠ 0 := by simp
    simpa only [second, inv_smul_smul₀ hn] using
      (tensorLevel s n).smul_mem (S⁻¹ ^ i.val * S⁻¹ ^ j.val)⁻¹ (second_mem s i j)


/-- The tensor model of the braid action intertwines the mixed-coordinate model. -/
def tensorBraid (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (n : ℕ) :
    GroupOn n →* (Module.End k (tensorHighest q s n))ˣ :=
  (Units.map ((tensorEquiv q s hd hr n).conjAlgEquiv k).toMonoidHom).comp (braid hr n)

theorem tensorBraid_apply (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0)
    (g : GroupOn n) (v : highest q s n) :
    (tensorBraid hd hr n g).val (tensorEquiv q s hd hr n v) =
      tensorEquiv q s hd hr n ((braid hr n g).val v) := by
  let e := tensorEquiv q s hd hr n
  change e ((braid hr n g).val (e.symm (e v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The tensor action of each generator is the normalized local crossing, on all
realized vectors in the kernel of E. -/
theorem tensorBraid_σ (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0)
    (i : Fin (n-1)) (v : highest q s n) :
    ((tensorBraid hd hr n (GroupOn.σ i)).val (tensorEquiv q s hd hr n v)).val =
      realize s n (crossing q s i v.val) := by
  rw [tensorBraid_apply, tensorEquiv_apply, braid_σ]

/-- The highest vectors in the tensor product are indexed by the increasing pairs. -/
def pairEquiv (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (n : ℕ) :
    (Pair n → k) ≃ₗ[k] tensorHighest q s n :=
  (equiv hr n).trans (tensorEquiv q s hd hr n)

theorem pairEquiv_apply (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0) (x : Pair n → k) :
    (pairEquiv hd hr n x).val = columns q s n x := by
  rw [pairEquiv, LinearEquiv.trans_apply, tensorEquiv_apply, equiv_apply, realize_lift]

/-- Lawrence–Krammer and the quantum action are linearly equivalent over the given field. -/
theorem pairEquiv_intertwines (hd : d ≠ 0) (hr : raiseTwoCoeff q s ≠ 0)
    (g : GroupOn n) (x : Pair n → k) :
    (tensorBraid hd hr n g).val (pairEquiv hd hr n x) =
      pairEquiv hd hr n (Matrix.mulVec (rep (s⁻¹ ^ 2) (-q ^ 2) n g).val x) := by
  simp only [pairEquiv, LinearEquiv.trans_apply, tensorBraid_apply, braid_equiv]

/-- For generic parameters this gives a faithful braid representation on the weight
sⁿ q⁻⁴ subspace of the Verma tensor power annihilated by E. -/
theorem faithful_tensor_action [CharZero k] (hind : AlgebraicIndependent ℚ ![Q,S]) (n : ℕ) :
    (∀ x : Tensor k n, x ∈ tensorHighest q s n ↔
      tensorPowerRep (Verma.rep q s) n (gen q K) x = (S ^ n * Q⁻¹ ^ 4) • x ∧
      tensorPowerRep (Verma.rep q s) n (gen q E) x = 0) ∧
    Module.finrank k (tensorHighest q s n) = n.choose 2 ∧
    Function.Injective (tensorBraid (denominator_ne hind) (raiseTwoCoeff_ne_zero hind) n) := by
  have hd := denominator_ne hind
  have hr := raiseTwoCoeff_ne_zero hind
  refine ⟨fun x => ?_, ?_, fun a b e => ?_⟩
  · rw [tensorHighest, Submodule.mem_inf, mem_tensorLevel_iff (pow_injective hind),
      LinearMap.mem_ker]
  · exact (tensorEquiv q s hd hr n).finrank_eq.symm.trans (finrank_highest hr n)
  · apply braid_injective hr n hind
    apply Units.ext
    exact ((tensorEquiv q s hd hr n).conjAlgEquiv k).injective (congrArg Units.val e)

end CatLib.LawrenceKrammer.WeightTwo
end
