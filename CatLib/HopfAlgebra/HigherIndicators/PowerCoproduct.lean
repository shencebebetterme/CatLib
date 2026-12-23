/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:17:07 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.CyclicCoproduct

/-! # Coproduct of a permuted Sweedler power -/

@[expose] public section

noncomputable section
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

variable (k H) in
/-- Collect entries of an n by m grid down each column, in row order σ. -/
def columns (m : ℕ) (σ : Equiv.Perm (Fin n)) : Tensor k H (n*m) →ₗ[k] Tensor k H m :=
  lift (MultilinearMap.domDomCongr (cross σ (Equiv.refl (Fin m)))
    ((MultilinearMap.mkPiAlgebraFin k (n*m) _).compLinearMap (fun l =>
      (slot k H (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n m) l)).1).toLinearMap)))

theorem columns_apply (σ : Equiv.Perm (Fin n)) (v : Fin (n*m) → H) :
    columns k H m σ (tprod k v) =
      tprod k (fun j : Fin m => ordered (fun i : Fin n => v (pack (σ i) j))) := by
  unfold columns
  rw [lift.tprod, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
  change ordered (fun l => slot k H (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm n m) l)).1
      (v (cross σ (Equiv.refl _) l))) = _
  rw [ordered_cast (Nat.mul_comm m n), ordered_grid, ← ordered_slots]
  simp only [cross_pack, Fin.cast_cast, Fin.cast_refl, id_eq, pack, Equiv.symm_apply_apply,
    Equiv.refl_apply, ordered_map]

theorem columns_prod (σ : Equiv.Perm (Fin n)) (x : Fin n → Tensor k H m) :
    ordered (fun i => x (σ i)) =
      columns k H m σ (ordered fun i => block k H m i (x i)) := by
  refine blocks_ext (MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin k n _))
    ((columns k H m σ).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin k n _).compLinearMap (block k H m))) ?_ x
  intro v
  change ordered (fun i => tprod k (v (σ i))) =
    columns k H m σ (ordered fun i => block k H m i (tprod k (v i)))
  rw [tensor_prod (v := fun i => v (σ i)), block_prod, columns_apply]
  simp only [pack, Equiv.symm_apply_apply, Function.uncurry_apply_pair]

theorem delta_power (σ : Equiv.Perm (Fin n)) (x : H) :
    delta k m (power k σ x) = columns k H m σ (delta k (n*m) x) := by
  let L := (coproduct k H m).toLinearMap.comp (multiply k H σ)
  have e := evaluate (fun i => (block k H m i).comp (delta k m)) L
    (columns k H m σ) (by
      intro v
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, multiply_apply,
        ordered_map, coproduct_apply]
      exact columns_prod σ (fun i => delta k m (v i))) x
  simp only [block_delta, toConv_ofConv, L, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, coproduct_apply] at e
  unfold delta
  rw [ordered_grid (n := n) (m := m)]
  exact e

variable (k H) in
def binary : Tensor k H 2 →ₗ[k] H ⊗[k] H :=
  lift ((MultilinearMap.mkPiAlgebraFin k 2 _).compLinearMap (fun i =>
    if i = 0 then Algebra.TensorProduct.includeLeft.toLinearMap
    else Algebra.TensorProduct.includeRight.toLinearMap))

theorem binary_apply (v : Fin 2 → H) : binary k H (tprod k v) = v 0 ⊗ₜ[k] v 1 := by
  simp [binary, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem binary_delta (x : H) : binary k H (delta k 2 x) = comul x := by
  let f : Fin 2 → H →ₗ[k] H ⊗[k] H := fun i =>
    if i = 0 then Algebra.TensorProduct.includeLeft.toLinearMap
    else Algebra.TensorProduct.includeRight.toLinearMap
  rw [evaluate f (binary k H) LinearMap.id (fun v => by rw [binary, lift.tprod]; rfl),
    ordered_succ, ordered_succ, show ordered (fun i : Fin 0 => toConv (f i.succ.succ)) = 1
      from by simp [ordered], mul_one, (ℛ k x).convMul_apply]
  simp [f, Algebra.TensorProduct.tmul_mul_tmul, (ℛ k x).eq]


theorem pack_even [NeZero n] (i : Fin n) :
    pack i (0 : Fin 2) + 1 = pack i 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  have h : (1 : Fin (n*2)).val = 1 := by
    rw [← Nat.cast_one (R := Fin (n*2)), Fin.val_natCast, Nat.mod_eq_of_lt]
    have := i.isLt
    omega
  rw [h]
  change (0 + 2 * i.val + 1) % (n*2) = 1 + 2 * i.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem pack_odd [NeZero n] (i : Fin n) :
    pack i (1 : Fin 2) + 1 = pack (i+1) 0 := by
  apply Fin.ext
  rw [Fin.val_add]
  have h : (1 : Fin (n*2)).val = 1 := by
    rw [← Nat.cast_one (R := Fin (n*2)), Fin.val_natCast, Nat.mod_eq_of_lt]
    have := i.isLt
    omega
  rw [h]
  change (1 + 2 * i.val + 1) % (n*2) = 0 + 2 * (i+1).val
  have e : i + 1 = ((i.val+1 : ℕ) : Fin n) := by simp
  rw [e, Fin.val_natCast, zero_add, ← Nat.mul_mod_mul_left]
  congr 1 <;> omega

theorem trace_shift (f : H →ₗ[k] k) (hf : ∀ a b, f (a*b) = f (b*a))
    [NeZero n] (v : Fin n → H) (l : ℕ) :
    f (ordered (fun i => v (i + (l : Fin n)))) = f (ordered v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let w := fun i : Fin n => v (i + (l : Fin n))
    have e : (fun i : Fin n => v (i + (↑(l+1) : Fin n))) =
        fun i => w (finRotate _ i) := by
      funext i
      simp [w, finRotate_apply, add_assoc, add_comm (1 : Fin n)]
    rw [e, ← ih]
    change _ = f (ordered w)
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rw [ordered_rotate, ordered_succ w, hf]


/-- The two contractions coincide for trace functionals if translating the rows by
one amounts to rotating the entries in their prescribed order. -/
theorem Cocomm.contract {x : H} (hx : Cocomm k x) [NeZero n] (σ : Equiv.Perm (Fin n))
    (l : ℕ) (hσ : ∀ i, σ (i + (l : Fin n)) = σ i + 1)
    (f : H →ₗ[k] k) (hf : ∀ a b, f (a*b) = f (b*a)) :
    TensorProduct.lid k H (f.rTensor H (comul (R := k) (power k σ x))) =
    TensorProduct.rid k H (f.lTensor H (comul (R := k) (power k σ x))) := by
  let C := (binary k H).comp (columns k H 2 σ)
  let L := ((TensorProduct.lid k H).toLinearMap.comp (f.rTensor H)).comp C
  let R := ((TensorProduct.rid k H).toLinearMap.comp (f.lTensor H)).comp C
  let S := shift k H (Equiv.addRight (1 : Fin (n * 2)))
  have eq : L = R.comp S.toLinearMap := by
    apply PiTensorProduct.ext
    ext v
    simp only [L, R, C, S, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, shift_tprod, columns_apply, binary_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, TensorProduct.rid_tmul, Function.comp_apply,
      Equiv.coe_addRight]
    have t := trace_shift f hf (fun i => v (pack (σ i) (0 : Fin 2))) l
    refine congrArg₂ (fun (a : k) (b : H) => a • b) (t.symm.trans ?_) ?_
    · apply congrArg f
      apply congrArg ordered
      funext i
      rw [hσ, pack_odd]
    · apply congrArg ordered
      funext i
      rw [pack_even]
  rw [← binary_delta, delta_power]
  change L (delta k (n*2) x) = R (delta k (n*2) x)
  have s : S (delta k (n*2) x) = delta k (n*2) x := by
    simpa [S] using hx.translate (n := n*2) 1
  rw [eq, LinearMap.comp_apply, AlgHom.toLinearMap_apply, s]

end CatLib.Sweedler
