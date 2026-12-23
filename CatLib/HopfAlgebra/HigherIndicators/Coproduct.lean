/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:04:34 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Iterating a coproduct by convolution of the tensor inclusions -/

@[expose] public section

noncomputable section
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

def ordered {A : Type*} [Monoid A] (f : Fin n → A) := (List.ofFn f).prod

theorem ordered_succ {A : Type*} [Monoid A] (f : Fin (n+1) → A) :
    ordered f = f 0 * ordered (fun i : Fin n => f i.succ) := by
  simp [ordered, List.ofFn_succ]

abbrev Tensor (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] (n : ℕ) :=
  PiTensorProduct k (fun _ : Fin n => H)

def slot (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] (i : Fin n) :
    H →ₐ[k] Tensor k H n := singleAlgHom (A := fun _ => H) i

def delta (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Bialgebra k H] (n : ℕ) :
    H →ₗ[k] Tensor k H n :=
  (ordered (fun i : Fin n => toConv (slot k H i).toLinearMap)).ofConv


section

variable {A B M : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid M] [Module k M]

/-- Two expressions agreeing on independent inputs agree on the legs of any
iterated coproduct. The two products may take place in different algebras. -/
theorem transfer (f : Fin n → H →ₗ[k] A) (g : Fin n → H →ₗ[k] B)
    (L : A →ₗ[k] M) (R : B →ₗ[k] M)
    (h : ∀ x : Fin n → H, L (ordered fun i => f i (x i)) = R (ordered fun i => g i (x i)))
    (x : H) :
    L ((ordered fun i => toConv (f i)).ofConv x) =
    R ((ordered fun i => toConv (g i)).ofConv x) := by
  induction n generalizing L R x with
  | zero =>
    have e := h Fin.elim0
    simp [ordered] at e
    simp [ordered, Algebra.algebraMap_eq_smul_one, e]
  | succ n ih =>
    rw [ordered_succ, ordered_succ (fun i => toConv (g i)),
      (ℛ k x).convMul_apply, (ℛ k x).convMul_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ =>
      ih (fun i => f i.succ) (fun i => g i.succ)
        (L.comp (LinearMap.mulLeft k (f 0 ((ℛ k x).left j))))
        (R.comp (LinearMap.mulLeft k (g 0 ((ℛ k x).left j)))) ?_ _
    intro v
    simpa only [ordered_succ, Fin.cons_succ, Fin.cons_zero, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] using h (Fin.cons ((ℛ k x).left j) v)

end

theorem ordered_map {A B : Type*} [Monoid A] [Monoid B] {F : Type*}
    [FunLike F A B] [MonoidHomClass F A B] (g : F) (x : Fin n → A) :
    g (ordered x) = ordered (fun i => g (x i)) := by
  simp [ordered, map_list_prod, List.map_ofFn, Function.comp_def]

theorem ordered_single {A : Type*} [Monoid A] (a : A) (j : Fin n) :
    ordered (fun i => if i = j then a else 1) = a := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [ordered_succ]
    cases j using Fin.cases with
    | zero => simp [ordered]
    | succ j => simpa [Ne.symm (Fin.succ_ne_zero j)] using ih j

theorem ordered_slots (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Algebra k H]
    (x : Fin n → H) :
    ordered (fun i => slot k H i (x i)) = tprod k x := by
  change ordered (fun i => tprodMonoidHom k (Pi.mulSingle i (x i))) = tprodMonoidHom k x
  rw [← ordered_map]
  apply congrArg (tprodMonoidHom k)
  funext j
  change Pi.evalMonoidHom (fun _ => H) j (ordered fun i => Pi.mulSingle i (x i)) = _
  rw [ordered_map]
  convert ordered_single (x j) j using 2
  funext i
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]


theorem evaluate {A M : Type*} [Semiring A] [Algebra k A] [AddCommMonoid M] [Module k M]
    (f : Fin n → H →ₗ[k] A) (L : Tensor k H n →ₗ[k] M) (R : A →ₗ[k] M)
    (h : ∀ x : Fin n → H, L (tprod k x) = R (ordered fun i => f i (x i)))
    (x : H) : L (delta k n x) = R ((ordered fun i => toConv (f i)).ofConv x) :=
  transfer (fun i => (slot k H i).toLinearMap) f L R (fun v => by
    simp only [AlgHom.toLinearMap_apply, ordered_slots, h]) x

section
variable {A : Type*} [Semiring A] [Algebra k A]

theorem conv_algebra (f : Fin n → H →ₐ[k] A)
    (h : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    ∃ F : H →ₐ[k] A, F.toLinearMap = (ordered fun i => toConv (f i).toLinearMap).ofConv := by
  induction n with
  | zero =>
    refine ⟨(Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H), ?_⟩
    simp [ordered, LinearMap.convOne_def]
  | succ n ih =>
    obtain ⟨F, hf⟩ := ih (fun i => f i.succ) fun i j e =>
      h _ _ (Fin.succ_injective _ |>.ne e)
    have hc (a b : H) : Commute (f 0 a) (F b) := by
      change f 0 a * F.toLinearMap b = F.toLinearMap b * f 0 a
      rw [hf]
      refine transfer (fun i : Fin n => (f i.succ).toLinearMap)
        (fun i => (f i.succ).toLinearMap) (LinearMap.mulLeft k (f 0 a))
        (LinearMap.mulRight k (f 0 a)) ?_ b
      intro v
      exact Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact h 0 i.succ (Ne.symm (Fin.succ_ne_zero _)) a _
    refine ⟨(Algebra.TensorProduct.lift (f 0) F hc).comp (Bialgebra.comulAlgHom k H), ?_⟩
    rw [ordered_succ]
    ext x
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      (ℛ k x).convMul_apply, ← (ℛ k x).eq, map_sum, Algebra.TensorProduct.lift_tmul,
      ← hf]

end


theorem slot_commute (i j : Fin n) (e : i ≠ j) (a b : H) :
    Commute (slot k H i a) (slot k H j b) := by
  apply Commute.tprod
  change (Pi.mulSingle i a : Fin n → H) * Pi.mulSingle j b =
    Pi.mulSingle j b * Pi.mulSingle i a
  funext l
  by_cases h : l = i
  · simp [h, e]
  · simp [h]

/-- The iterated coproduct preserves the algebra structure. -/
def coproduct (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] (n : ℕ) :
    H →ₐ[k] Tensor k H n :=
  (conv_algebra (slot k H (n := n)) slot_commute).choose

theorem coproduct_apply (x : H) : coproduct k H n x = delta k n x :=
  DFunLike.congr_fun (conv_algebra (slot k H (n := n)) slot_commute).choose_spec x

end CatLib.Sweedler
