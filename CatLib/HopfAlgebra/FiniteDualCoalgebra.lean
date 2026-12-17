/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The finite dual coalgebra of an arbitrary algebra (§1.12) -/

@[expose] public section
noncomputable section

namespace CatLib.FiniteDual

open TensorProduct Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]
variable {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Evaluate a tensor against a pair of linear forms. -/
def pair (f : Dual k V) (g : Dual k W) : V ⊗[k] W →ₗ[k] k :=
  TensorProduct.lift (f.smulRight g)

@[simp] theorem pair_tmul (f : Dual k V) (g : Dual k W) (v : V) (w : W) :
    pair f g (v ⊗ₜ[k] w) = f v * g w := rfl

/-- Separating families of linear forms on each factor separate points of the
algebraic tensor product, without a finite-dimensionality assumption. -/
theorem tensor_ext [Module.Free k W] {ι κ : Type*} (f : ι → Dual k V) (g : κ → Dual k W)
    (hf : ∀ x y : V, (∀ i, f i x = f i y) → x = y)
    (hg : ∀ x y : W, (∀ j, g j x = g j y) → x = y)
    {s t : V ⊗[k] W} (h : ∀ i j, pair (f i) (g j) s = pair (f i) (g j) t) : s = t := by
  let b := Module.Free.chooseBasis k W
  let L (i : ι) := (TensorProduct.lid k W).toLinearMap ∘ₗ (f i).rTensor W
  have eval (i j) (z : V ⊗[k] W) : g j (L i z) = pair (f i) (g j) z := by
    induction z with
    | tmul v w => simp [L]
    | add u v hu hv => simp [hu, hv]
  have hl (i) : L i s = L i t :=
    hg _ _ (fun j => (eval i j s).trans ((h i j).trans (eval i j t).symm))
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext a
  apply hf
  intro i
  have coord (z : V ⊗[k] W) :
      f i (TensorProduct.equivFinsuppOfBasisRight b z a) = b.coord a (L i z) := by
    induction z with
    | tmul v w => simp [L, mul_comm]
    | add u v hu hv => simpa [map_add] using congrArg₂ (· + ·) hu hv
  rw [coord, coord, hl]

universe u
variable (k) (A : Type u) [Ring A] [Algebra k A]
local notation "D" => (finiteDual k A : Type _)

private instance : Module.Free k D := Module.Free.of_divisionRing (K := k) (V := D)

private instance : Module.Free k (D ⊗[k] D) :=
  Module.Free.of_basis ((Module.Free.chooseBasis k D).tensorProduct (Module.Free.chooseBasis k D))

/-- Evaluation at an algebra element, restricted to its finite dual. -/
def ev (a : A) : Dual k D := (LinearMap.applyₗ (R := k) a).comp (finiteDual k A).subtype

private theorem ev_ext (u v : D) (h : ∀ x, ev k A x u = ev k A x v) : u = v :=
  Subtype.ext (LinearMap.ext h)

/-- Every finite-dual functional factors through a finite-dimensional quotient
whose transposed multiplication gives its coproduct tensor. -/
theorem exists_comul (f : D) :
    ∃ t : D ⊗[k] D, ∀ a b : A, pair (V := D) (W := D) (ev k A a) (ev k A b) t = f.val (a * b) := by
  obtain ⟨I, hI, van⟩ := f.property
  let Q := A ⧸ I.asIdeal
  let q : A →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  let : FiniteDimensional k Q := hI
  let F : Q →ₗ[k] k := (I.asIdeal.restrictScalars k).liftQ f.val (fun x hx => van x hx)
  let j : Dual k Q →ₗ[k] D :=
    (q.toLinearMap.dualMap).codRestrict _ fun g => ⟨I, hI, fun x hx => by
      change g (Ideal.Quotient.mk I.asIdeal x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  let e := TensorProduct.dualDistribEquiv k Q Q
  let t := e.symm (F.comp (LinearMap.mul' k Q))
  refine ⟨TensorProduct.map j j t, fun a b => ?_⟩
  have eval (z : Dual k Q ⊗[k] Dual k Q) :
      pair (V := D) (W := D) (ev k A a) (ev k A b) (TensorProduct.map j j z) =
      e z ((q a) ⊗ₜ[k] (q b)) := by
    induction z with
    | tmul u v => simp [e, ev, j, mul_comm]
    | add u v hu hv => simp [hu, hv]
  rw [eval]
  change (e (e.symm _) : Dual k (Q ⊗[k] Q)) _ = _
  rw [e.apply_symm_apply]
  change F (q a * q b) = _
  rw [← map_mul]
  rfl

/-- The transpose of multiplication takes values in the tensor square of the finite dual. -/
def comul : D →ₗ[k] D ⊗[k] D where
  toFun f := (exists_comul k A f).choose
  map_add' f g := by
    apply tensor_ext (V := D) (W := D) (ev k A) (ev k A) (ev_ext k A) (ev_ext k A)
    intro a b
    simp only [map_add, (exists_comul k A _).choose_spec]
    rfl
  map_smul' c f := by
    apply tensor_ext (V := D) (W := D) (ev k A) (ev k A) (ev_ext k A) (ev_ext k A)
    intro a b
    simp only [map_smul, RingHom.id_apply, (exists_comul k A _).choose_spec]
    rfl

theorem comul_eval (f : D) (a b : A) :
    pair (V := D) (W := D) (ev k A a) (ev k A b) (comul k A f) = f.val (a * b) :=
  (exists_comul k A f).choose_spec a b

private theorem triple_ext {s t : D ⊗[k] (D ⊗[k] D)}
    (h : ∀ a b c : A,
      pair (V := D) (W := D ⊗[k] D) (ev k A a) (pair (V := D) (W := D) (ev k A b) (ev k A c)) s =
      pair (V := D) (W := D ⊗[k] D) (ev k A a) (pair (V := D) (W := D) (ev k A b) (ev k A c)) t) : s = t := by
  apply tensor_ext (V := D) (W := D ⊗[k] D) (ev k A) (fun xy : A × A => pair (V := D) (W := D) (ev k A xy.1) (ev k A xy.2)) (ev_ext k A)
  · intro x y eq
    exact tensor_ext (V := D) (W := D) (ev k A) (ev k A) (ev_ext k A) (ev_ext k A) (fun b c => eq (b, c))
  · intro a xy
    exact h a xy.1 xy.2

/-- EGNO 1.12.2. On the finite dual, transposed multiplication is coassociative
and evaluation at the unit is its left and right counit. -/
instance coalgebra : Coalgebra k D where
  comul := comul k A
  counit := ev k A 1
  coassoc := by
    apply LinearMap.ext
    intro f
    apply triple_ext k A
    intro a b c
    let eval₂ (x y : A) := pair (V := D) (W := D) (ev k A x) (ev k A y)
    let eval₃ := pair (V := D) (W := D ⊗[k] D) (ev k A a) (eval₂ b c)
    have left (s : D ⊗[k] D) :
        eval₃ (TensorProduct.assoc k D D D ((comul k A).rTensor D s)) = eval₂ (a*b) c s := by
      induction s with
      | tmul u v =>
        have assoc_eval (t : D ⊗[k] D) : eval₃ (TensorProduct.assoc k D D D (t ⊗ₜ[k] v)) =
            eval₂ a b t * ev k A c v := by
          induction t with
          | tmul p q => simp [eval₃, eval₂, mul_assoc]
          | add p q hp hq => simp [add_tmul, hp, hq, add_mul]
        simp only [LinearMap.rTensor_tmul, assoc_eval]
        rw [show eval₂ a b (comul k A u) = _ from comul_eval k A u a b]
        rfl
      | add p q hp hq => simp [hp, hq]
    have right (s : D ⊗[k] D) : eval₃ ((comul k A).lTensor D s) = eval₂ a (b*c) s := by
      induction s with
      | tmul u v =>
        change pair _ _ (u ⊗ₜ[k] comul k A v) = _
        simp only [pair_tmul, eval₂, comul_eval]
        rfl
      | add p q hp hq => simp [hp, hq]
    change eval₃ _ = eval₃ _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [left, right]
    simp [eval₂, comul_eval, mul_assoc]
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro f
    apply (TensorProduct.lid k D).injective
    apply ev_ext k A
    intro a
    have h (s : D ⊗[k] D) :
        ev k A a (TensorProduct.lid k D ((ev k A 1).rTensor D s)) =
        pair (V := D) (W := D) (ev k A 1) (ev k A a) s := by
      induction s with
      | tmul u v => simp
      | add u v hu hv => simp [hu, hv]
    change ev k A a (TensorProduct.lid k D ((ev k A 1).rTensor D (comul k A f))) =
      ev k A a (TensorProduct.lid k D (1 ⊗ₜ[k] f))
    rw [h, comul_eval]
    simp [ev]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro f
    apply (TensorProduct.rid k D).injective
    apply ev_ext k A
    intro a
    have h (s : D ⊗[k] D) :
        ev k A a (TensorProduct.rid k D ((ev k A 1).lTensor D s)) =
        pair (V := D) (W := D) (ev k A a) (ev k A 1) s := by
      induction s with
      | tmul u v => simp [mul_comm]
      | add u v hu hv => simp [hu, hv]
    change ev k A a (TensorProduct.rid k D ((ev k A 1).lTensor D (comul k A f))) =
      ev k A a (TensorProduct.rid k D (f ⊗ₜ[k] 1))
    rw [h, comul_eval]
    simp [ev]

/-- The counit is the transpose of the unit map. -/
@[simp] theorem counit_apply (f : D) : Coalgebra.counit (R := k) f = f.val 1 := rfl

/-- EGNO 1.12.3. If every finite-dimensional representation is zero, each
cofinite ideal is the whole algebra, so all finite-dual functionals vanish. -/
theorem eq_bot_of_no_finite_dimensional_modules
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k M] [FiniteDimensional k M],
      (A →ₐ[k] Module.End k M) → Subsingleton M) :
    finiteDual k A = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  obtain ⟨I, hI, van⟩ := hf
  let Q := A ⧸ I.asIdeal
  let q : A →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  let : FiniteDimensional k Q := hI
  have zero : Subsingleton Q := h Q ((Algebra.lmul k Q).comp q)
  apply (Submodule.mem_bot k).mpr
  ext x
  exact van x (Ideal.Quotient.eq_zero_iff_mem.mp (zero.elim (q x) 0))
end CatLib.FiniteDual
