/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/YangBaxter/GenericVermaPower.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.VermaBraiding
public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.TensorAction
public import CatLib.BraidGroup.Garside

/-! # The normalized braiding on double lowerings

The Verma tensor words are numbered from the right. Reversing the Artin indices
amounts to conjugation by the Garside element. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace CatLib.LawrenceKrammer.WeightTwo
open QuantumSL2 QuantumSL2.Verma ArtinBraid CatLib.YangBaxter

variable {k : Type*} [Field k] (q s : kˣ) {n : ℕ}
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "β" => ((s⁻¹ : kˣ) : k)
local notation "δ" => (S - β)

variable {q} (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

/-- The full braid group action indexed consistently with the basis of tensor words. -/
def powerBraid (n : ℕ) : GroupOn n →* (Module.End k (Tensor k n))ˣ :=
  (Verma.braid s hq n).comp (MulAut.conj (garside n)).toMonoidHom

@[simp] theorem powerBraid_σ (i : Fin (n-1)) :
    (powerBraid s hq n (GroupOn.σ i)).val =
      TensorPower.adjacentOperator k (ℕ →₀ k) n i.rev (braiding q s) := by
  change (Verma.braid s hq n (garside n * GroupOn.σ i * (garside n)⁻¹)).val = _
  rw [garside_mul_σ, mul_inv_cancel_right, Verma.braid_σ]

theorem powerBraid_intertwines (g : GroupOn n) :
    Hopf.IsRepHom (Hopf.tensorPowerRep (Verma.rep q s) n)
      (Hopf.tensorPowerRep (Verma.rep q s) n) (powerBraid s hq n g).val :=
  Verma.braid_intertwines s hq _

include hq in
theorem gamma_low :
    gamma q s 1 1 = δ ∧ gamma q s 2 1 = raiseTwoCoeff q s ∧
      gamma q s 2 2 = doubleRaiseCoeff q s := by
  have hγ := gamma_step s hq
  have hγ₀ := gamma_zero q s
  have hq1 : ((q ^ ((1 : ℕ) : ℤ) : kˣ) : k) - ((q ^ (-((1 : ℕ) : ℤ)) : kˣ) : k) ≠ 0 := by
    simpa using zpow_sub_zpow_neg_ne_zero hq 0
  have g11 : gamma q s 1 1 = (s : k) - (s⁻¹ : kˣ) := by
    apply mul_right_cancel₀ hq1
    have := hγ 1 0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add, hγ₀, pow_zero, mul_one, one_mul] at this
    rw [Nat.cast_one, this]
    simp [raiseScalar, mul_comm]
  have g21 : gamma q s 2 1 = LawrenceKrammer.raiseTwoCoeff q s := by
    apply mul_right_cancel₀ hq1
    have := hγ 2 0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add, hγ₀, pow_zero, mul_one, one_mul] at this
    rw [Nat.cast_one, this]
    simp only [raiseScalar, LawrenceKrammer.raiseTwoCoeff]
    norm_num [zpow_ofNat]
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    field_simp
    ring
  have g22 : gamma q s 2 2 = LawrenceKrammer.doubleRaiseCoeff q s := by
    apply mul_right_cancel₀ (zpow_sub_zpow_neg_ne_zero hq 1)
    have := hγ 2 1
    rw [g21] at this
    simp only [Nat.reduceAdd, Nat.reduceSub] at this
    rw [this]
    simp only [raiseScalar, LawrenceKrammer.raiseTwoCoeff, LawrenceKrammer.doubleRaiseCoeff,
      pow_one, Nat.cast_one]
    norm_num [zpow_ofNat]
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    have hs0 : (s : k) ≠ 0 := s.ne_zero
    field_simp
    ring
  exact ⟨g11,g21,g22⟩

/-- Adjacent action on arbitrary tensor words, expressed using the right-hand indexing. -/
theorem powerBraid_word (i : Fin (n-1)) (a b : Fin n) (ha : a.val = i) (hb : b.val = i.val+1)
    (x : Fin n → ℕ) :
    (powerBraid s hq n (GroupOn.σ i)).val (word k x) =
      ∑ m ∈ Finset.range (x b + 1),
        (β ^ (x b + x a) * Q ^ (2 * (x b - m) * (x a + m)) * gamma q s (x b) m) •
          word k (Function.update (Function.update x b (x a + m)) a (x b - m)) := by
  rw [powerBraid_σ, word, TensorPower.adjacentOperator_tprod i.rev (a := b.rev) (b := a.rev)
    (by simp [Fin.ext_iff,Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
    (by simp [Fin.val_rev]; omega), Fin.rev_rev, Fin.rev_rev, braiding_v, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, TensorPower.insertTwo_tmul, word]
  congr 2
  funext j
  simp only [Function.update_apply,Fin.rev_eq_iff]
  split_ifs <;> rfl

section low
variable (i : Fin (n-1)) (a b : Fin n) (ha : a.val = i) (hb : b.val = i.val+1)

private theorem update_two {u v : Fin n → ℕ} {p r : ℕ}
    (hab : a ≠ b) (h₁ : v a = p) (h₂ : v b = r)
    (h : ∀ j, j ≠ a → j ≠ b → u j = v j) :
    Function.update (Function.update u b r) a p = v := by
  funext j
  by_cases hja : j = a
  · subst j; simp [h₁]
  by_cases hjb : j = b
  · subst j; simp [hab.symm, h₂]
  simp [hja,hjb,h j hja hjb]

include ha hb

theorem act_disjoint (j l : Fin n) (hja : j ≠ a) (hjb : j ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    (powerBraid s hq n (GroupOn.σ i)).val (second s j l) = second s j l := by
  have hab : a ≠ b := by omega
  have ea : (unitWord j + unitWord l) a = 0 := by simp [unitWord,hja.symm,hla.symm]
  have eb : (unitWord j + unitWord l) b = 0 := by simp [unitWord,hjb.symm,hlb.symm]
  rw [second,map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  simp [update_two a b hab ea eb (fun _ _ _ => rfl)]

theorem act_first (j : Fin n) (hja : j ≠ a) (hjb : j ≠ b) :
    (powerBraid s hq n (GroupOn.σ i)).val (second s a j) = second s b j := by
  have hab : a ≠ b := by omega
  have ea : (unitWord a + unitWord j) a = 1 := by simp [unitWord,hja.symm]
  have eb : (unitWord a + unitWord j) b = 0 := by simp [unitWord,hjb.symm,hab.symm]
  have hu : Function.update (Function.update (unitWord a + unitWord j) b 1) a 0 =
      unitWord b + unitWord j := by
    apply update_two a b hab
    · simp [unitWord,hab,hja.symm]
    · simp [unitWord,hjb.symm]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  rw [second,second,map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  simp only [Finset.sum_range_one,zero_add,Nat.sub_zero,pow_zero,
    mul_one,gamma_zero,add_zero,hu,smul_smul,Units.val_inv_eq_inv_val,hb,ha,pow_succ]
  congr 1
  ring

theorem act_second (j : Fin n) (hja : j ≠ a) (hjb : j ≠ b) :
    (powerBraid s hq n (GroupOn.σ i)).val (second s b j) =
      β ^ 2 • second s a j + (1 - β ^ 2) • second s b j := by
  have hab : a ≠ b := by omega
  have ea : (unitWord b + unitWord j) a = 0 := by simp [unitWord,hja.symm,hab]
  have eb : (unitWord b + unitWord j) b = 1 := by simp [unitWord,hjb.symm]
  have hu : Function.update (Function.update (unitWord b + unitWord j) b 0) a 1 =
      unitWord a + unitWord j := by
    apply update_two a b hab
    · simp [unitWord,hja.symm]
    · simp [unitWord,hjb.symm,hab.symm]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  rw [second,second,map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  norm_num [Finset.sum_range_succ,(gamma_low s hq).1,hu,
    update_two a b hab ea eb (fun _ _ _ => rfl),smul_add,smul_smul,hb,ha,pow_succ]
  congr 2
  · ring
  · have := s.ne_zero
    field_simp

theorem act_aa :
    (powerBraid s hq n (GroupOn.σ i)).val (second s a a) = second s b b := by
  have hab : a ≠ b := by omega
  have ea : (unitWord a + unitWord a) a = 2 := by simp [unitWord]
  have eb : (unitWord a + unitWord a) b = 0 := by simp [unitWord,hab.symm]
  have hu : Function.update (Function.update (unitWord a + unitWord a) b 2) a 0 =
      unitWord b + unitWord b := by
    apply update_two a b hab
    · simp [unitWord,hab]
    · simp [unitWord]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  rw [second,second,map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  norm_num [hu,smul_smul,hb,ha,pow_succ]
  congr 1
  ring

theorem act_ab :
    (powerBraid s hq n (GroupOn.σ i)).val (second s a b) =
      (β ^ 2 * Q ^ 2) • second s a b + (β * δ) • second s b b := by
  have hab : a ≠ b := by omega
  have ea : (unitWord a + unitWord b) a = 1 := by simp [unitWord,hab]
  have eb : (unitWord a + unitWord b) b = 1 := by simp [unitWord,hab.symm]
  have hu : Function.update (Function.update (unitWord a + unitWord b) b 2) a 0 =
      unitWord b + unitWord b := by
    apply update_two a b hab
    · simp [unitWord,hab]
    · simp [unitWord]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  rw [second,second,map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  norm_num [Finset.sum_range_succ,(gamma_low s hq).1,hu,
    update_two a b hab ea eb (fun _ _ _ => rfl),smul_add,smul_smul,hb,ha,pow_succ]
  congr 2 <;> ring

theorem act_bb :
    (powerBraid s hq n (GroupOn.σ i)).val (second s b b) =
      β ^ 4 • second s a a + (β ^ 3 * Q ^ 2 * raiseTwoCoeff q s) • second s a b +
        (β ^ 2 * doubleRaiseCoeff q s) • second s b b := by
  have hab : a ≠ b := by omega
  have ea : (unitWord b + unitWord b) a = 0 := by simp [unitWord,hab]
  have eb : (unitWord b + unitWord b) b = 2 := by simp [unitWord]
  have hu : Function.update (Function.update (unitWord b + unitWord b) b 0) a 2 =
      unitWord a + unitWord a := by
    apply update_two a b hab
    · simp [unitWord]
    · simp [unitWord,hab.symm]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  have hv : Function.update (Function.update (unitWord b + unitWord b) b 1) a 1 =
      unitWord a + unitWord b := by
    apply update_two a b hab
    · simp [unitWord,hab]
    · simp [unitWord,hab.symm]
    · intro l hla hlb; simp [unitWord,hla,hlb]
  simp only [second]
  rw [map_smul,powerBraid_word _ _ _ _ _ ha hb,ea,eb]
  norm_num [Finset.sum_range_succ,(gamma_low s hq).2.1,(gamma_low s hq).2.2,hu,hv,
    update_two a b hab ea eb (fun _ _ _ => rfl),smul_add,smul_smul,hb,ha,pow_succ]
  congr 2 <;> ring

end low
end CatLib.LawrenceKrammer.WeightTwo
end
