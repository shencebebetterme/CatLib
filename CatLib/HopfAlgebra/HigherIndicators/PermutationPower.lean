/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:06:37 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Coproduct

/-! # Sweedler powers indexed by permutations and their iteration -/

@[expose] public section

noncomputable section
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

abbrev pack (i : Fin n) (j : Fin m) : Fin (n*m) := finProdFinEquiv (i,j)

def cross (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n*m)) :=
  (finCongr (Nat.mul_comm n m)).trans <| finProdFinEquiv.symm.trans <|
    (Equiv.prodComm _ _).trans <| (Equiv.prodCongr σ τ).trans finProdFinEquiv

theorem cross_pack (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin m) (j : Fin n) :
    cross σ τ (Fin.cast (Nat.mul_comm m n) (pack i j)) = pack (σ j) (τ i) := by
  simp [cross, pack, finCongr]

theorem ordered_grid {A : Type*} [Monoid A] (x : Fin (n*m) → A) :
    ordered x = ordered fun i : Fin n => ordered fun j : Fin m => x (pack i j) := by
  unfold ordered
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  change (List.ofFn _).prod = _
  congr 2
  funext j
  apply congrArg x
  ext
  change i.val * m + j.val = j.val + m * i.val
  rw [Nat.mul_comm, Nat.add_comm]

theorem ordered_cast {A : Type*} [Monoid A] (e : m = n) (x : Fin n → A) :
    ordered x = ordered fun i : Fin m => x (Fin.cast e i) := by subst m; rfl

variable (k H) in
def multiply (σ : Equiv.Perm (Fin n)) : Tensor k H n →ₗ[k] H :=
  lift (MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin k n H))

theorem multiply_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → H) :
    multiply k H σ (tprod k v) = ordered (fun i => v (σ i)) := by
  rw [multiply, lift.tprod]
  rfl

variable (k) in
/-- Multiply the legs of the iterated coproduct in the order given by σ. -/
def power (σ : Equiv.Perm (Fin n)) : H →ₗ[k] H := (multiply k H σ).comp (delta k n)

theorem power_id (x : H) :
    power k (Equiv.refl (Fin n)) x = (toConv (LinearMap.id : H →ₗ[k] H) ^ n).ofConv x := by
  have h := evaluate (fun _ : Fin n => (LinearMap.id : H →ₗ[k] H))
    (multiply k H (Equiv.refl _)) LinearMap.id (fun v => multiply_apply _ v) x
  simpa [power, ordered, List.ofFn_const] using h

theorem blocks_ext {M : Type*} [AddCommMonoid M] [Module k M]
    (L R : MultilinearMap k (fun _ : Fin n => Tensor k H m) M)
    (h : ∀ v : Fin n → Fin m → H, L (fun i => tprod k (v i)) = R (fun i => tprod k (v i)))
    (x : Fin n → Tensor k H m) : L x = R x := by
  suffices ∀ s : Finset (Fin n), ∀ y : Fin n → Tensor k H m,
      (∀ i ∉ s, ∃ v : Fin m → H, y i = tprod k v) → L y = R y from
    this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    choose v hv using fun i => hy i (by simp)
    rw [show y = fun i => tprod k (v i) from funext hv]
    exact h v
  | @insert i s hi ih =>
    intro y hy
    have e : L.toLinearMap y i = R.toLinearMap y i := by
      apply PiTensorProduct.ext
      ext v
      apply ih (Function.update y i (tprod k v))
      intro j hj
      by_cases a : j = i
      · subst j; exact ⟨v, Function.update_self ..⟩
      · rw [Function.update_of_ne a]; exact hy j (by simp [a, hj])
    simpa using DFunLike.congr_fun e (y i)


variable (k H) in
/-- Place all factors of a tensor in one consecutive block. -/
def block (m : ℕ) (i : Fin n) : Tensor k H m →ₗ[k] Tensor k H (n*m) :=
  lift ((MultilinearMap.mkPiAlgebraFin k m _).compLinearMap
    (fun j => (slot k H (pack i j)).toLinearMap))

theorem block_apply (i : Fin n) (v : Fin m → H) :
    block k H m i (tprod k v) = ordered fun j => slot k H (pack i j) (v j) := by
  rw [block, lift.tprod]
  rfl

theorem block_delta (i : Fin n) :
    (block k H m i).comp (delta k m) =
      (ordered fun j : Fin m => toConv (slot k H (pack i j)).toLinearMap).ofConv := by
  ext x
  exact evaluate (fun j => (slot k H (pack i j)).toLinearMap)
    (block k H m i) LinearMap.id (fun v => block_apply i v) x

theorem block_prod (v : Fin n → Fin m → H) :
    ordered (fun i => block k H m i (tprod k (v i))) =
      tprod k (fun l : Fin (n*m) => Function.uncurry v (finProdFinEquiv.symm l)) := by
  rw [← ordered_slots, ordered_grid]
  simp only [block_apply, pack, Equiv.symm_apply_apply, Function.uncurry_apply_pair]

theorem tensor_prod (v : Fin n → Fin m → H) :
    ordered (fun i => tprod k (v i)) = tprod k (fun j => ordered fun i => v i j) := by
  change ordered (fun i => tprodMonoidHom k (v i)) = tprodMonoidHom k _
  rw [← ordered_map]
  apply congrArg (tprodMonoidHom k)
  funext j
  exact ordered_map (Pi.evalMonoidHom (fun _ => H) j) v

theorem grid_multiply (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : Fin n → Tensor k H m) :
    multiply k H τ (ordered fun i => x (σ i)) =
      multiply k H (cross σ τ) (ordered fun i => block k H m i (x i)) := by
  refine blocks_ext ((multiply k H τ).compMultilinearMap (MultilinearMap.domDomCongr σ
    (MultilinearMap.mkPiAlgebraFin k n _)))
    ((multiply k H (cross σ τ)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin k n _).compLinearMap (block k H m))) ?_ x
  intro v
  change multiply k H τ (ordered fun i => tprod k (v (σ i))) =
    multiply k H (cross σ τ) (ordered fun i => block k H m i (tprod k (v i)))
  rw [tensor_prod (v := fun i => v (σ i)), block_prod, multiply_apply, multiply_apply,
    ordered_cast (Nat.mul_comm m n), ordered_grid]
  simp only [cross_pack, pack, Equiv.symm_apply_apply, Function.uncurry_apply_pair]


/-- Kashina–Sommerhäuser–Zhu §1.3. The crossing of the two indices
keeps coproduct order and multiplication order separate. -/
theorem iterate (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (x : H) :
    power k τ (power k σ x) = power k (cross σ τ) x := by
  let L := (multiply k H τ).comp ((coproduct k H m).toLinearMap.comp (multiply k H σ))
  have e := evaluate (fun i => (block k H m i).comp (delta k m)) L
    (multiply k H (cross σ τ)) (by
      intro v
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, multiply_apply,
        ordered_map, coproduct_apply]
      exact grid_multiply σ τ (fun i => delta k m (v i))) x
  simp only [block_delta, toConv_ofConv, L, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, coproduct_apply] at e
  unfold power
  simp only [LinearMap.comp_apply]
  unfold delta
  rw [ordered_grid (n := n) (m := m)]
  exact e

theorem power_one (x : H) : power k (Equiv.refl (Fin 1)) x = x := by
  rw [power_id, pow_one]
  rfl

end CatLib.Sweedler
