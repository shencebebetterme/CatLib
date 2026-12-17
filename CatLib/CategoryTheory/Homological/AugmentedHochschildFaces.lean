/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:23:46 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.AugmentedHochschild
public import CatLib.TensorCategory.Module.HochschildFaces
public import CatLib.TensorCategory.CoendReconstruction.TensorFiberEvaluation

/-! # The Hochschild differential on ordinary tensors

The two outside terms use the augmentation. The internal faces multiply
adjacent arguments in their written order, with alternating signs.
-/

@[expose] public section
noncomputable section
namespace CatLib.AugmentedHochschild
open CategoryTheory Limits MonoidalCategory Module TensorProduct MatrixCoefficient InternalHochschild
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {H : Type u} [Ring H] [Algebra k H]

/-- The unsigned first internal face, minus the remaining alternating faces.
The subtractions give signs +, −, +, … before the outer subtraction in d. -/
def internalFaces {S R : Type*} [Sub R] [Zero R] (mul : S → S → S) :
    (n : ℕ) → ((Fin n → S) → R) → (Fin (n+1) → S) → R
  | 0, _, _ => 0
  | n+1, f, w =>
    f (Fin.cons (mul (w 0) (w 1)) (fun j => w j.succ.succ)) -
      internalFaces mul n (fun v => f (Fin.cons (w 0) v)) (w ∘ Fin.succ)

theorem comp_cons {S T : Type*} (p : S → T) (a : S) {n} (v : Fin n → S) :
    p ∘ Fin.cons a v = Fin.cons (p a) (p ∘ v) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Applying a multiplication-preserving map to all entries commutes with every merge. -/
theorem internalFaces_map {S T R : Type*} [Sub R] [Zero R] (p : S → T)
    (m : S → S → S) (m' : T → T → T) (hm : ∀ x y, p (m x y) = m' (p x) (p y))
    (n : ℕ) (f : (Fin n → T) → R) (w : Fin (n+1) → S) :
    internalFaces m n (fun v => f (p ∘ v)) w = internalFaces m' n f (p ∘ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [internalFaces, comp_cons, hm, Function.comp_apply]
    exact congrArg₂ (· - ·) rfl (ih (fun v => f (Fin.cons (p (w 0)) v)) (w ∘ Fin.succ))

local notation "A" => algebraObject k H
local notation "V" => ModuleCat.of k H

theorem middle_apply (n : ℕ) (f : power (C := ModuleCat k) (A) n →ₗ[k] k) (w : Fin (n+1) → H) :
    f ((middle (A) n).hom (purePower (V) (n+1) w)) =
      internalFaces (· * ·) n (fun v => f (purePower (V) n v)) w := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    let v := w ∘ Fin.succ
    let g := f.comp (TensorProduct.mk k H (power (C := ModuleCat k) (A) n) (w 0))
    change f (((w 0 * w 1) ⊗ₜ[k] purePower (V) n (v ∘ Fin.succ)) -
      ((w 0) ⊗ₜ[k] (show ↑(tensorPowerObject (C := ModuleCat k) (V) n) from (middle (A) n).hom (purePower (V) (n+1) v)))) = _
    rw [map_sub]
    change _ - g ((middle (A) n).hom (purePower (V) (n+1) v)) = _
    rw [ih g v]
    simp only [internalFaces, purePower, Fin.cons_zero, Fin.cons_succ, Function.comp_def]
    rfl

/-- The rightmost Hochschild face splits off the final argument. -/
theorem splitLast_pure (n : ℕ) (w : Fin (n+1) → H) :
    (splitLast (A) n).hom.hom (purePower (V) (n+1) w) =
      purePower (V) n (w ∘ Fin.castSucc) ⊗ₜ[k] w (Fin.last n) := by
  induction n with
  | zero =>
    change (TensorProduct.lid k H).symm ((TensorProduct.rid k H) (w 0 ⊗ₜ[k] 1)) = _
    simp [purePower]
  | succ n ih =>
    let v := w ∘ Fin.succ
    change (TensorProduct.assoc k H (power (C := ModuleCat k) (A) n) H).symm
      ((w 0) ⊗ₜ[k] (splitLast (A) n).hom.hom (purePower (V) (n+1) v)) = _
    rw [ih]
    rfl

variable (ε : H →ₐ[k] k)

/-- The augmented Hochschild formula, evaluated on an arbitrary list of entries. -/
theorem differential_pure (n : ℕ) (f : power (C := ModuleCat k) (A) n ⟶ ModuleCat.of k k)
    (w : Fin (n+1) → H) :
    (InternalHochschild.differential (A) k (trivialBimodule k H ε) n f).hom
        (purePower (V) (n+1) w) =
      ε (w 0) * f.hom (purePower (V) n (w ∘ Fin.succ)) -
        internalFaces (· * ·) n (fun v => f.hom (purePower (V) n v)) w -
        ((-1 : ℤ)^n) • (ε (w (Fin.last n)) * f.hom (purePower (V) n (w ∘ Fin.castSucc))) := by
  rw [InternalHochschild.differential_eq]
  change ε (w 0) * f.hom (purePower (V) n (w ∘ Fin.succ)) -
    f.hom ((middle (A) n).hom (purePower (V) (n+1) w)) -
    ((-1 : ℤ)^n) • (show k from (f ▷ (A).X ≫ (trivialBimodule k H ε).actRight).hom
      ((splitLast (A) n).hom.hom (purePower (V) (n+1) w))) = _
  rw [middle_apply, splitLast_pure]
  rfl

end CatLib.AugmentedHochschild
