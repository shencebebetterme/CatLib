/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.SchurWeyl.Operators
public import CatLib.HopfAlgebra.Quantum.GLHecke
public import CatLib.HopfAlgebra.Quantum.GLTensorPower
public import Mathlib.RingTheory.Bialgebra.GroupLike

@[expose] public section
/-! # Word coordinates for the quantum group action

The weights of the prefix or suffix are differences of multiplicities of
letters. Transporting the generators identifies the image of the quantum
group and supplies commutation with exchanges. -/

open scoped TensorProduct

namespace CatLib.QuantumSchurWeyl
open HeckeAlgebra.WordOperators
open QuantumGroup (E F)
open QuantumGroup.GL

variable {K : Type*} [Field K] {n : ℕ} (q : Kˣ)

/-- The product of the eigenvalues of a Cartan element at the letters at some positions. -/
theorem prod_zpow_eq (s : Finset (Fin n)) (e : Fin n → ℤ) :
    ∏ j ∈ s, (q : K) ^ e j = (q : K) ^ ∑ j ∈ s, e j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ q.ne_zero, ih]

section
variable {N : ℕ}
/-- The pure tensor with eigenvectors at some positions and a changed letter at one. -/
theorem tprod_scaled (f : Fin n → Fin N) (m : Fin n) (y : Fin N) (s : Finset (Fin n))
    (hm : m ∉ s) (e : Fin n → ℤ) (g : Fin n → (Fin N → K))
    (hg : ∀ j, g j = if j = m then Pi.basisFun K (Fin N) y
      else if j ∈ s then (q : K) ^ e j • Pi.basisFun K (Fin N) (f j)
      else Pi.basisFun K (Fin N) (f j)) :
    wordEquiv K N n (PiTensorProduct.tprod K g) =
      (q : K) ^ (∑ j ∈ s, e j) • bas (Function.update f m y) := by
  classical
  have hg' : g = fun j => (if j ∈ s then (q : K) ^ e j else 1) •
      Pi.basisFun K (Fin N) (Function.update f m y j) := by
    funext j
    rw [hg]
    rcases eq_or_ne j m with rfl | hj
    · simp [hm]
    · rw [ite_eq_right hj, Function.update_of_ne hj]
      split_ifs <;> simp
  rw [hg', MultilinearMap.map_smul_univ, map_smul, wordEquiv_tprod, Fintype.prod_ite_mem,
    prod_zpow_eq]

end

section Generators
variable {r : ℕ} (ok : (q:K) ≠ (q:K)⁻¹)
local notation "N" => (r+1)
local notation "D" => QuantumGroup.Datum.typeA q r ok
local notation "L" => lattice q r ok
local notation "π" => Hopf.tensorPowerRep (vectorRep q r ok) n

private theorem root_coord (i : Fin r) (x : Fin N) :
    (L).root i x = (if x = i.castSucc then 1 else 0) - if x = i.succ then 1 else 0 := by
  simp [lattice, Pi.single_apply]

/-- A Cartan generator in the basis of words. -/
theorem conj_tensorPowerRep_K (a : Fin N) :
    toWords K N n (π ((L).toral (Pi.single a 1))) = cartan (q : K) a := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, tensorPower_toral,
    PiTensorProduct.map_tprod]
  simp only [vectorRep_toral, QuantumGroup.weight_eq]
  rw [MultilinearMap.map_smul_univ, map_smul, wordEquiv_tprod, prod_zpow_eq, cartan, diagonal_bas,
    ← zpow_natCast, letterCount, Finset.card_filter, Nat.cast_sum]
  simp [Pi.single_apply]

/-- A raising generator in the basis of words. -/
theorem conj_tensorPowerRep_E (i : Fin r) :
    toWords K N n (π ((L).ofRoot (E D i))) =
      raise (q : K) (i.castSucc) (i.succ) := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, Hopf.tensorPowerRep_skew_tprod _ ((L).isSkewPrimitive_E i)
    IsGroupLikeElem.one, map_one, map_sum, raise_bas]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hf : f m = i.succ
  · rw [ite_eq_left hf, tprod_scaled q f m (i.castSucc) (Finset.Ioi m) (by simp)
      (fun j => (L).root i (f j))]
    · rw [excess]
      simp only [root_coord]
    · intro j
      rcases lt_trichotomy j m with h | h | h
      · simp [h, h.ne, h.not_gt]
      · subst h
        simp [hf, -Pi.basisFun_apply]
      · simp [h, h.ne', h.not_gt, vectorRep_toral, QuantumGroup.weight_eq, -Pi.basisFun_apply]
  · rw [ite_eq_right hf, MultilinearMap.map_coord_zero _ m, map_zero]
    simp [hf, -Pi.basisFun_apply]

/-- A lowering generator in the basis of words. -/
theorem conj_tensorPowerRep_F (i : Fin r) :
    toWords K N n (π ((L).ofRoot (F D i))) =
      lower (q : K) (i.castSucc) (i.succ) := by
  refine hom_ext_bas fun f => ?_
  rw [toWords_bas, Hopf.tensorPowerRep_skew_tprod _ ((L).isSkewPrimitive_F i)
    ((L).isGroupLike_toral _), map_one, map_sum, lower_bas]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hf : f m = i.castSucc
  · rw [ite_eq_left hf, tprod_scaled q f m (i.succ) (Finset.Iio m) (by simp)
      (fun j => -(L).root i (f j))]
    · rw [excess, Finset.sum_neg_distrib]
      simp only [root_coord]
    · intro j
      rcases lt_trichotomy j m with h | h | h
      · simp [h, h.ne, vectorRep_toral, QuantumGroup.weight_eq, -Pi.basisFun_apply]
      · subst h
        simp [hf, -Pi.basisFun_apply]
      · simp [h.ne', h.not_gt]
  · rw [ite_eq_right hf, MultilinearMap.map_coord_zero _ m, map_zero]
    simp [hf, -Pi.basisFun_apply]

/-- In the basis of words the image of the quantum group is the algebra of the first action. -/
theorem map_range_tensorPowerRep :
    (π).range.map (toWords K N n).toAlgHom =
      actionAlgebra (q : K) := by
  rw [range_tensorPower, AlgHom.map_adjoin, actionAlgebra]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, (⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨a, conj_tensorPowerRep_K q ok a⟩
    · exact Or.inr ⟨_, _, rfl, Or.inl (conj_tensorPowerRep_E q ok i)⟩
    · exact Or.inr ⟨_, _, rfl, Or.inr (conj_tensorPowerRep_F q ok i)⟩
  · rintro (⟨a, rfl⟩ | ⟨a, b, hab, h⟩)
    · exact ⟨_, ⟨_, Or.inl (Or.inl ⟨a, rfl⟩), rfl⟩, conj_tensorPowerRep_K q ok a⟩
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin r, a = i.castSucc ∧ b = i.succ :=
        ⟨⟨a, by omega⟩, rfl, Fin.ext hab⟩
      rcases h with rfl | rfl
      · exact ⟨_, ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, conj_tensorPowerRep_E q ok i⟩
      · exact ⟨_, ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩, conj_tensorPowerRep_F q ok i⟩

end Generators

/-- A non-root of unity defines an admissible quantum datum. -/
theorem admissible {c : K} (hc : c ≠ 0) (hroot : ∀ k : ℕ, 0 < k → c ^ k ≠ 1) : c ≠ c⁻¹ := by
  intro h
  apply hroot 2 (by decide)
  rw [pow_two]
  exact (congrArg (c * ·) h).trans (mul_inv_cancel₀ hc)

/-- The commutation proved on the tensor square, transported to the
coordinate model. -/
theorem commute_exchange_of_mem {c : K} (hc : c ≠ 0)
    (hroot : ∀ k : ℕ, 0 < k → c ^ k ≠ 1) {N : ℕ}
    {x : Module.End K ((Fin n → Fin N) →₀ K)} (hx : x ∈ actionAlgebra c)
    {u v : Fin n} (huv : v.val = u.val + 1) : Commute x (exchange c u v) := by
  let z : Kˣ := Units.mk0 c hc
  let i : Fin (n-1) := ⟨u.val, by omega⟩
  have hi : posL i = u := Fin.ext rfl
  have hj : posR i = v := Fin.ext huv.symm
  cases N with
  | zero =>
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, _⟩ | ⟨j, _⟩ := ha <;> exact j.elim0
    | algebraMap r => exact Algebra.commute_algebraMap_left r _
    | add _ _ _ _ h g => exact h.add_left g
    | mul _ _ _ _ h g => exact h.mul_left g
  | succ r =>
    have h : (z:K) ≠ (z:K)⁻¹ := admissible hc hroot
    change x ∈ actionAlgebra (z:K) at hx
    rw [← map_range_tensorPowerRep z h] at hx
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
    rw [← hi, ← hj]
    change Commute (toWords K (r+1) n _) (exchange (z:K) _ _)
    rw [← conj_adjacentOperator z i]
    exact (Commute.symm (show Commute (QuantumGroup.jimboOperator z (r+1) n i)
      (Hopf.tensorPowerRep (vectorRep z r h) n a) from
      isRepHom_jimboOperator z r n h i a)).map (toWords K (r+1) n)

end CatLib.QuantumSchurWeyl
