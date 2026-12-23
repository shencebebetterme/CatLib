/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:12:09 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.PermutationPower
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Cyclic symmetry of the iterated coproduct on cocommutative elements -/

@[expose] public section

noncomputable section
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

def Cocomm (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Bialgebra k H] (x : H) :=
  TensorProduct.comm k H H (comul (R := k) x) = comul x

theorem Cocomm.swap {x : H} (h : Cocomm k x) {A : Type*} [Semiring A] [Algebra k A]
    (f g : WithConv (H →ₗ[k] A)) (c : ∀ a b, Commute (f.ofConv a) (g.ofConv b)) :
    (f*g).ofConv x = (g*f).ofConv x := by
  let r := ℛ k x
  let s : Coalgebra.Repr k x (H × H) :=
    ⟨r.index, r.right, r.left, by
      simpa only [← r.eq, map_sum, TensorProduct.comm_tmul] using
        (show TensorProduct.comm k H H (comul x) = comul x from h) |>.trans r.eq.symm⟩
  rw [r.convMul_apply, s.convMul_apply g f]
  exact Finset.sum_congr rfl fun i _ => (c _ _).eq

def tailSlot (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] (i : Fin n) :
    H →ₐ[k] Tensor k H (n+1) := slot k H i.succ

def tailDelta (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Bialgebra k H] (n : ℕ) :
    WithConv (H →ₗ[k] Tensor k H (n+1)) :=
  ordered fun i : Fin n => toConv (tailSlot k H i).toLinearMap

theorem head_tail_commute (a b : H) :
    Commute (slot k H (0 : Fin (n+1)) a) ((tailDelta k n).ofConv b) := by
  refine transfer (fun i => (tailSlot k H i).toLinearMap)
    (fun i => (tailSlot k H i).toLinearMap) (LinearMap.mulLeft k (slot k H 0 a))
    (LinearMap.mulRight k (slot k H 0 a)) ?_ b
  intro v
  exact Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact slot_commute 0 i.succ (Ne.symm (Fin.succ_ne_zero _)) a _

def shift (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] (e : Equiv.Perm (Fin n)) :
    Tensor k H n →ₐ[k] Tensor k H n :=
  liftAlgHom (MultilinearMap.domDomCongr e (tprod k (s := fun _ : Fin n => H)))
    rfl (fun x y => by
      rw [MultilinearMap.domDomCongr_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply]
      exact map_mul (tprodMonoidHom k) (x ∘ e) (y ∘ e))

theorem shift_tprod (e : Equiv.Perm (Fin n)) (v : Fin n → H) :
    shift k H e (tprod k v) = tprod k (v ∘ e) := by
  change lift (MultilinearMap.domDomCongr e (tprod k (s := fun _ : Fin n => H))) (tprod k v) = _
  rw [lift.tprod]
  rfl


theorem shift_slot (e : Equiv.Perm (Fin n)) (i : Fin n) (a : H) :
    shift k H e.symm (slot k H i a) = slot k H (e i) a := by
  unfold slot
  rw [singleAlgHom_apply, singleAlgHom_apply, shift_tprod]
  apply congrArg (tprod k)
  funext j
  simp only [Function.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply,
    Equiv.symm_apply_eq]

theorem shift_delta (e : Equiv.Perm (Fin n)) (x : H) :
    shift k H e.symm (delta k n x) =
      (ordered fun i => toConv (slot k H (e i)).toLinearMap).ofConv x := by
  change (((shift k H e.symm).convPostcomp
    (ordered fun i => toConv (slot k H i).toLinearMap)).ofConv x) = _
  rw [ordered_map]
  have a (i : Fin n) : (shift k H e.symm).convPostcomp (C := H)
      (toConv (slot k H i).toLinearMap) = toConv (slot k H (e i)).toLinearMap :=
    WithConv.ext (LinearMap.ext (shift_slot e i))
  simp only [a]

theorem ordered_rotate {A : Type*} [Monoid A] (f : Fin (n+1) → A) :
    ordered (fun i => f (finRotate _ i)) = ordered (fun i : Fin n => f i.succ) * f 0 := by
  have h : (fun i => f (finRotate _ i)) = Fin.snoc (Fin.tail f) (f 0) := by
    rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
  rw [h, ordered, List.ofFn_succ']
  simp [List.concat_eq_append, ordered, Fin.tail]

theorem delta_cons (x : H) :
    delta k (n+1) x =
      (toConv (slot k H (0 : Fin (n+1))).toLinearMap * tailDelta k n).ofConv x := by
  rw [delta, ordered_succ]; rfl

theorem shift_cons (x : H) :
    shift k H (finRotate (n+1)).symm (delta k (n+1) x) =
      (tailDelta k n * toConv (slot k H (0 : Fin (n+1))).toLinearMap).ofConv x := by
  rw [shift_delta, ordered_rotate (fun i => toConv (slot k H i).toLinearMap)]; rfl

theorem Cocomm.rotate {x : H} (h : Cocomm k x) :
    shift k H (finRotate (n+1)).symm (delta k (n+1) x) = delta k (n+1) x := by
  rw [shift_cons, delta_cons]
  exact (h.swap _ _ head_tail_commute).symm


theorem Cocomm.translate {x : H} (h : Cocomm k x) [NeZero n] (r : ℕ) :
    shift k H (Equiv.addRight (r : Fin n)) (delta k n x) = delta k n x := by
  have he (e f : Equiv.Perm (Fin n)) (t : Tensor k H n) :
      shift k H e (shift k H f t) = shift k H (e.trans f) t := by
    have eq : (shift k H e).comp (shift k H f) = shift k H (e.trans f) := by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext
      ext v
      simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.comp_apply, shift_tprod]
      rfl
    exact DFunLike.congr_fun eq t
  have hid (t : Tensor k H n) : shift k H (Equiv.refl _) t = t := by
    have eq : shift k H (Equiv.refl (Fin n)) = AlgHom.id k _ := by
      apply AlgHom.toLinearMap_injective
      apply PiTensorProduct.ext
      ext v
      exact shift_tprod _ v
    rw [eq]; rfl
  induction r with
  | zero =>
    rw [Nat.cast_zero, show Equiv.addRight (0 : Fin n) = Equiv.refl _ from
      Equiv.ext fun i => add_zero i]
    exact hid _
  | succ r ih =>
    have a : Equiv.addRight ((↑(r+1) : Fin n)) =
        (finRotate n).trans (Equiv.addRight (r : Fin n)) := by
      ext i
      simp only [Equiv.coe_addRight, Equiv.trans_apply, finRotate_apply, Nat.cast_succ]
      simp [add_assoc, add_comm (1 : Fin n)]
    rw [a, ← he, ih]
    have g : shift k H (finRotate n).symm (delta k n x) = delta k n x := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact h.rotate
    simpa only [he, Equiv.self_trans_symm, hid] using congrArg (shift k H (finRotate n)) g.symm

end CatLib.Sweedler
