/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.WordOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Module
public import CatLib.HopfAlgebra.Quantum.JimboRMatrix
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

@[expose] public section
/-! # The two actions in the word basis

A word records the basis vectors of a tensor. The coordinates are given
by the tensor product basis. The exchange operators are Jimbo crossings
and the root operators alter one letter weighted by its prefix or suffix.
-/

open scoped TensorProduct
namespace CatLib.QuantumSchurWeyl
open QuantumGroup (jimboRMatrix jimboRMatrix_tmul)

open HeckeAlgebra HeckeAlgebra.WordOperators

variable {K : Type*} [Field K] {N n : ℕ}

/-- Jimbo's operator at the positions `u`, `v`: `q` on equal letters, the exchange of an
increasing pair, and the exchange plus `q - q⁻¹` times the word on a decreasing pair. -/
noncomputable def exchange (q : K) (u v : Fin n) : Module.End K ((Fin n → Fin N) →₀ K) :=
  q⁻¹ • op (q * q) q (fun _ => q * q) u v

/-- On equal letters the exchange operator is `q`. -/
theorem exchange_bas_of_eq {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f u = f v) : exchange q u v (bas f) = q • bas f := by
  rw [exchange, LinearMap.smul_apply, op_bas, h, alpha_self, beta_self, zero_smul, add_zero,
    smul_smul, inv_mul_cancel_left₀ hq]

/-- An increasing pair is exchanged. -/
theorem exchange_bas_of_lt {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f u < f v) : exchange q u v (bas f) = bas (f ∘ Equiv.swap u v) := by
  rw [exchange, LinearMap.smul_apply, op_bas, alpha_of_lt _ _ h, beta_of_lt _ h, zero_smul,
    zero_add, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- A decreasing pair is exchanged, and the word is added with the coefficient `q - q⁻¹`. -/
theorem exchange_bas_of_gt {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f v < f u) :
    exchange q u v (bas f) = (q - q⁻¹) • bas f + bas (f ∘ Equiv.swap u v) := by
  rw [exchange, LinearMap.smul_apply, op_bas, alpha_of_gt _ _ h, beta_of_gt _ h, smul_add,
    smul_smul, smul_smul, inv_mul_cancel₀ hq, one_smul]
  congr 2
  field_simp

/-- The coefficients of the image of a vector under an exchange operator. -/
theorem exchange_apply (q : K) (u v : Fin n) (y : (Fin n → Fin N) →₀ K) (f : Fin n → Fin N) :
    exchange q u v y f = q⁻¹ * (alpha (q * q) (fun _ => q * q) (f u) (f v) * y f +
      beta q (f u) (f v) * y (f ∘ Equiv.swap u v)) := by
  rw [exchange, LinearMap.smul_apply, Finsupp.smul_apply, op_apply, smul_eq_mul]

/-- The operator that multiplies every word by the value of `φ` at it. -/
noncomputable def diagonal :
    ((Fin n → Fin N) → K) →ₐ[K] Module.End K ((Fin n → Fin N) →₀ K) where
  toFun φ := Finsupp.linearCombination K fun f => φ f • bas f
  map_one' := hom_ext_bas fun f => by simp [bas]
  map_mul' φ ψ := hom_ext_bas fun f => by simp [bas, mul_comm]
  map_zero' := hom_ext_bas fun f => by simp [bas]
  map_add' φ ψ := hom_ext_bas fun f => by simp [bas]
  commutes' c := hom_ext_bas fun f => by simp [bas]

/-- The value of a diagonal operator on a word. -/
theorem diagonal_bas (φ : (Fin n → Fin N) → K) (f : Fin n → Fin N) :
    diagonal φ (bas f) = φ f • bas f := by
  simp [diagonal, bas]

/-- The number of times a letter occurs in a word. -/
def letterCount (f : Fin n → Fin N) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun m => f m = a).card

/-- The operator of the Cartan generator of the letter `a`: `q` to the number of times it
occurs. -/
noncomputable def cartan (q : K) (a : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  diagonal fun f => q ^ letterCount f a

/-- How much more often `a` occurs than `b` at the positions in `s`. -/
def excess (a b : Fin N) (s : Finset (Fin n)) (f : Fin n → Fin N) : ℤ :=
  ∑ p ∈ s, ((if f p = a then 1 else 0) - if f p = b then 1 else 0)

/-- The operator of the raising generator from the letter `b` to the letter `a`. -/
noncomputable def raise (q : K) (a b : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  Finsupp.linearCombination K fun f => ∑ m,
    if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0

/-- The operator of the lowering generator from the letter `a` to the letter `b`. -/
noncomputable def lower (q : K) (a b : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  Finsupp.linearCombination K fun f => ∑ m,
    if f m = a then q ^ (-excess a b (Finset.Iio m) f) • bas (Function.update f m b) else 0

/-- The value of a raising operator on a word. -/
theorem raise_bas (q : K) (a b : Fin N) (f : Fin n → Fin N) :
    raise q a b (bas f) = ∑ m,
      if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0 := by
  simp [raise, bas]

/-- The value of a lowering operator on a word. -/
theorem lower_bas (q : K) (a b : Fin N) (f : Fin n → Fin N) :
    lower q a b (bas f) = ∑ m,
      if f m = a then q ^ (-excess a b (Finset.Iio m) f) • bas (Function.update f m b) else 0 := by
  simp [lower, bas]

/-- An exchange of positions keeps the numbers of the letters. -/
theorem letterCount_comp (f : Fin n → Fin N) (σ : Equiv.Perm (Fin n)) (a : Fin N) :
    letterCount (f ∘ σ) a = letterCount f a :=
  Finset.card_equiv σ fun m => by simp

section Local

variable {u v : Fin n}

/-- The word with the letters `x`, `y` at the positions `u`, `v`. -/
def put₂ (f : Fin n → Fin N) (u v : Fin n) (x y : Fin N) : Fin n → Fin N :=
  Function.update (Function.update f u x) v y

/-- The letters written by `put₂`. -/
theorem put₂_apply (f : Fin n → Fin N) (huv : u ≠ v) (x y : Fin N) :
    put₂ f u v x y u = x ∧ put₂ f u v x y v = y ∧
      ∀ p, p ≠ u → p ≠ v → put₂ f u v x y p = f p :=
  ⟨by simp [put₂, huv], by simp [put₂], fun p hu hv => by simp [put₂, hu, hv]⟩

/-- Writing a word's own letters back changes nothing. -/
theorem put₂_self (f : Fin n → Fin N) : put₂ f u v (f u) (f v) = f := by
  simp [put₂]

/-- Exchanging the two positions exchanges the letters. -/
theorem put₂_swap (f : Fin n → Fin N) (huv : u ≠ v) (x y : Fin N) :
    put₂ f u v x y ∘ Equiv.swap u v = put₂ f u v y x := by
  funext p
  rcases eq_or_ne p u with rfl | hu
  · simp [put₂, huv]
  rcases eq_or_ne p v with rfl | hv
  · simp [put₂, huv]
  simp [put₂, Equiv.swap_apply_of_ne_of_ne hu hv, hu, hv]

end Local

/-- A word read backwards in reversed letters. -/
def flipWord : (Fin n → Fin N) ≃ (Fin n → Fin N) where
  toFun f := Fin.rev ∘ f ∘ Fin.rev
  invFun f := Fin.rev ∘ f ∘ Fin.rev
  left_inv f := by funext p; simp
  right_inv f := by funext p; simp

/-- The automorphism of the tensor space that flips the words. -/
noncomputable def flipMap : ((Fin n → Fin N) →₀ K) ≃ₗ[K] ((Fin n → Fin N) →₀ K) :=
  Finsupp.domLCongr flipWord

/-- The flip of a word. -/
theorem flipMap_bas (f : Fin n → Fin N) :
    flipMap (bas f : (Fin n → Fin N) →₀ K) = bas (flipWord f) := by
  simp [flipMap, bas]

/-- The flipped word with one letter changed. -/
theorem flipWord_update (f : Fin n → Fin N) (m : Fin n) (x : Fin N) :
    flipWord (Function.update f m x) = Function.update (flipWord f) m.rev x.rev := by
  funext p
  simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply]
  rcases eq_or_ne p m.rev with rfl | hp
  · simp
  · have : p.rev ≠ m := fun h => hp (by rw [← h, Fin.rev_rev])
    simp [hp, this]

/-- The flip turns a lowering operator into the raising operator of the reversed letters. -/
theorem flipMap_lower (q : K) (a b : Fin N) (y : (Fin n → Fin N) →₀ K) :
    flipMap (lower q a b y) = raise q b.rev a.rev (flipMap y) := by
  suffices h : flipMap.toLinearMap ∘ₗ lower q a b = raise q b.rev a.rev ∘ₗ flipMap.toLinearMap from
    LinearMap.congr_fun h y
  refine hom_ext_bas fun f => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flipMap_bas, lower_bas, raise_bas, map_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun m => ?_
  have hm : flipWord f m.rev = a.rev ↔ f m = a := by simp [flipWord]
  have hex : excess b.rev a.rev (Finset.Ioi m.rev) (flipWord f) =
      -excess a b (Finset.Iio m) f := by
    rw [excess, excess, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv Fin.revPerm (fun p => ?_) fun p _ => ?_
    · simp only [Fin.revPerm_apply, Finset.mem_Ioi, Finset.mem_Iio]
      exact Fin.rev_lt_iff.symm
    · simp [flipWord]
  simp only [Fin.revPerm_apply, hm, hex]
  split_ifs <;> simp [flipMap_bas, flipWord_update]

/-- The flip turns an exchange into that of the reversed positions. -/
theorem flipMap_exchange (q : K) (u v : Fin n) (y : (Fin n → Fin N) →₀ K) :
    flipMap (exchange q u v y) = exchange q v.rev u.rev (flipMap y) := by
  suffices h : flipMap.toLinearMap ∘ₗ exchange q u v = exchange q v.rev u.rev ∘ₗ flipMap.toLinearMap
    from LinearMap.congr_fun h y
  refine hom_ext_bas fun f => ?_
  have hsw : flipWord (f ∘ Equiv.swap u v) = flipWord f ∘ Equiv.swap v.rev u.rev := by
    funext p
    simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply]
    rcases eq_or_ne p u.rev with rfl | hpu
    · simp
    rcases eq_or_ne p v.rev with rfl | hpv
    · simp
    have h1 : p.rev ≠ u := fun h => hpu (by rw [← h, Fin.rev_rev])
    have h2 : p.rev ≠ v := fun h => hpv (by rw [← h, Fin.rev_rev])
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hpv hpu]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, exchange, LinearMap.smul_apply, op_bas,
    map_smul, map_add, flipMap_bas, ← hsw]
  simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply, Fin.rev_rev]
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · rw [alpha_of_lt _ _ h, alpha_of_lt _ _ (Fin.rev_lt_rev.2 h), beta_of_lt _ h,
      beta_of_lt _ (Fin.rev_lt_rev.2 h)]
  · simp [h, alpha_self, beta_self]
  · rw [alpha_of_gt _ _ h, alpha_of_gt _ _ (Fin.rev_lt_rev.2 h), beta_of_gt _ h,
      beta_of_gt _ (Fin.rev_lt_rev.2 h)]

/-- The Cartan operators and the raising and lowering operators of neighbouring letters. -/
def actionGenerators (q : K) : Set (Module.End K ((Fin n → Fin N) →₀ K)) :=
  {x | (∃ a, x = cartan q a) ∨
    ∃ a b : Fin N, (b : ℕ) = a + 1 ∧ (x = raise q a b ∨ x = lower q a b)}

/-- The algebra of operators generated by the action of the quantum group. -/
noncomputable def actionAlgebra (q : K) : Subalgebra K (Module.End K ((Fin n → Fin N) →₀ K)) :=
  Algebra.adjoin K (actionGenerators q)

/-- The coordinates of a tensor in the basis of words. -/
noncomputable def wordEquiv (K : Type*) [Field K] (N n : ℕ) :
    (⨂[K]^n (Fin N → K)) ≃ₗ[K] ((Fin n → Fin N) →₀ K) :=
  (_root_.Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K (Fin N)).repr

/-- The coordinates of a basis tensor. -/
theorem wordEquiv_tprod (f : Fin n → Fin N) :
    wordEquiv K N n (PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j)) = bas f := by
  rw [wordEquiv, ← _root_.Basis.piTensorProduct_apply (fun _ : Fin n => Pi.basisFun K (Fin N)) f, Module.Basis.repr_self]
  rfl

/-- The tensor of a word, as the inverse image. -/
theorem wordEquiv_symm_bas (f : Fin n → Fin N) :
    (wordEquiv K N n).symm (bas f) =
      PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j) :=
  (LinearEquiv.symm_apply_eq _).2 (wordEquiv_tprod f).symm

/-- The operators on the tensor power, in the basis of words. -/
noncomputable def toWords (K : Type*) [Field K] (N n : ℕ) :
    Module.End K (⨂[K]^n (Fin N → K)) ≃ₐ[K] Module.End K ((Fin n → Fin N) →₀ K) :=
  (wordEquiv K N n).conjAlgEquiv K

/-- An operator in the basis of words, on a word. -/
theorem toWords_bas (x : Module.End K (⨂[K]^n (Fin N → K))) (f : Fin n → Fin N) :
    toWords K N n x (bas f) =
      wordEquiv K N n (x (PiTensorProduct.tprod K fun j => Pi.basisFun K (Fin N) (f j))) := by
  simp [toWords, LinearEquiv.conjAlgEquiv_apply, wordEquiv_symm_bas]

variable (q : Kˣ)

/-- Jimbo's R-matrix on the factors `i`, `i + 1` is the exchange of these positions. -/
theorem conj_adjacentOperator (i : Fin (n - 1)) :
    toWords K N n (TensorPower.adjacentOperator K (Fin N → K) n i (jimboRMatrix q N)) =
      exchange (q : K) (posL i) (posR i) := by
  refine hom_ext_bas fun f => ?_
  set u : Fin n := posL i
  set v : Fin n := posR i
  have hne : u ≠ v := Fin.ne_of_val_ne (by simp [u, v, posL, posR])
  have hput : ∀ x y : Fin N, wordEquiv K N n (TensorPower.insertTwo hne
      (fun j => Pi.basisFun K (Fin N) (f j))
      (Pi.basisFun K (Fin N) x ⊗ₜ[K] Pi.basisFun K (Fin N) y)) = bas (put₂ f u v x y) := by
    intro x y
    rw [TensorPower.insertTwo_tmul, ← wordEquiv_tprod]
    congr 2
    funext j
    rw [put₂, ← Function.comp_def (Pi.basisFun K (Fin N)) f, ← Function.comp_update,
      ← Function.comp_update, Function.comp_apply]
  rw [toWords_bas, TensorPower.adjacentOperator_tprod i hne rfl rfl, jimboRMatrix_tmul]
  have hs := put₂_swap f hne (f u) (f v)
  rw [put₂_self] at hs
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · rw [exchange_bas_of_lt q.ne_zero h, ite_eq_right h.ne, ite_eq_right h.not_gt, add_zero, hput, hs]
  · rw [exchange_bas_of_eq q.ne_zero h, ite_eq_left h, map_smul, map_smul, hput, put₂_self]
  · rw [exchange_bas_of_gt q.ne_zero h, ite_eq_right h.ne', ite_eq_left h, map_add, map_smul, map_add,
      map_smul, hput, hput, put₂_self, hs, Units.val_inv_eq_inv_val, add_comm]

end CatLib.QuantumSchurWeyl
