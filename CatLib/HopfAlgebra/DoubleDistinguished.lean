/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Group-like elements of the Drinfeld double: they split as a product of a group-like element of
the Hopf algebra and a group-like linear form.
-/
public import CatLib.HopfAlgebra.AntipodeOfAntiHom
public import CatLib.HopfAlgebra.DoubleInduction
public import CatLib.HopfAlgebra.Drinfeld
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Group-like elements of the Drinfeld double -/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

section GroupLike

variable {k : Type*} [Field k]

variable {H : Type*} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A group-like linear form is multiplicative. -/
theorem Dual.apply_mul_of_isGroupLikeElem {β : Dual k H} (hβ : IsGroupLikeElem k β) (x y : H) :
    β (x * y) = β x * β y := by
  rw [← Dual.dualDistrib_comul_tmul]
  change Dual.dualDistrib k H (Coalgebra.comul (R := k) β) (x ⊗ₜ[k] y) = _
  rw [hβ.comul_eq_tmul_self, Dual.dualDistrib_tmul]

/-- A group-like linear form takes the value `1` at `1`. -/
theorem Dual.apply_one_of_isGroupLikeElem {β : Dual k H} (hβ : IsGroupLikeElem k β) : β 1 = 1 :=
  hβ.counit_eq_one

end GroupLike

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The projection `f ⊗ h ↦ f 1 • h` of the Drinfeld double `H⋆ ⊗ H` onto `H`: the counit of the
linear forms on the first factor. -/
def projRight : DrinfeldDouble k H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ (Dual.counit k H).rTensor H

/-- The projection `f ⊗ h ↦ ε h • f` of the Drinfeld double `H⋆ ⊗ H` onto the linear forms: the
counit of `H` on the second factor. -/
def projLeft : DrinfeldDouble k H →ₗ[k] Dual k H :=
  (TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H)

/-- The projection `projRight k H` sends `f ⊗ₜ h` to `f 1 • h`. -/
private theorem projRight_tmul (f : Dual k H) (h : H) :
    projRight k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H) = f 1 • h := by
  change TensorProduct.lid k H ((Dual.counit k H).rTensor H (f ⊗ₜ[k] h)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Dual.counit_apply]

/-- The projection `projLeft k H` sends `f ⊗ₜ h` to `ε h • f`, where `ε` is the counit of `H`. -/
private theorem projLeft_tmul (f : Dual k H) (h : H) :
    projLeft k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H) = Coalgebra.counit (R := k) h • f := by
  change TensorProduct.rid k (Dual k H)
    ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (f ⊗ₜ[k] h)) = _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The projection of the double onto `H` on a product `f h`. -/
theorem projRight_inl_mul_inr (f : Dual k H) (h : H) :
    projRight k H (inl k H f * inr k H h) = f 1 • h := by
  rw [inl_mul_inr, projRight_tmul]

/-- The projection of the double onto the linear forms on a product `f h`. -/
theorem projLeft_inl_mul_inr (f : Dual k H) (h : H) :
    projLeft k H (inl k H f * inr k H h) = Coalgebra.counit (R := k) h • f := by
  rw [inl_mul_inr, projLeft_tmul]

/-- The projection of the double onto `H` restricts to the identity of `H`. -/
theorem projRight_inr (h : H) : projRight k H (inr k H h) = h := by
  have := projRight_inl_mul_inr k H 1 h
  rwa [inl_one, one_mul, Dual.one_apply, Bialgebra.counit_one, one_smul] at this

/-- The projection of the double onto the linear forms restricts to the identity of the forms. -/
theorem projLeft_inl (f : Dual k H) : projLeft k H (inl k H f) = f := by
  have := projLeft_inl_mul_inr k H f 1
  rwa [inr_one, mul_one, Bialgebra.counit_one, one_smul] at this

/-- The coproduct of the double as a function of the coproducts of the two factors: the middle
exchange `(f₂ ⊗ f₁) ⊗ (h₁ ⊗ h₂) ↦ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`. -/
private def comulOfTensor :
    (Dual k H ⊗[k] Dual k H) ⊗[k] (H ⊗[k] H) →ₗ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H :=
  (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap

/-- The middle exchange `comulOfTensor k H` sends `(f₂ ⊗ₜ f₁) ⊗ₜ (h₁ ⊗ₜ h₂)` to the tensor of the
products `inl f₂ * inr h₁` and `inl f₁ * inr h₂` of the double. -/
private theorem comulOfTensor_tmul_tmul (f₂ f₁ : Dual k H) (h₁ h₂ : H) :
    comulOfTensor k H ((f₂ ⊗ₜ[k] f₁) ⊗ₜ[k] (h₁ ⊗ₜ[k] h₂)) =
      (inl k H f₂ * inr k H h₁) ⊗ₜ[k] (inl k H f₁ * inr k H h₂) := by
  rw [inl_mul_inr, inl_mul_inr]
  rfl

/-- The coproduct of the double on a product `f h`, through the coproducts of `f` and of `h`. -/
private theorem comul_inl_mul_inr (f : Dual k H) (h : H) :
    Coalgebra.comul (R := k) (inl k H f * inr k H h) =
      comulOfTensor k H ((TensorProduct.comm k _ _ (Dual.comul k H f)) ⊗ₜ[k] Coalgebra.comul h) := by
  rw [inl_mul_inr]
  rfl

/-- Applying `inl ∘ projLeft` to the first factor and `inr ∘ projRight` to the second factor of
`comulOfTensor k H (t ⊗ₜ s)` gives the tensor of the image under `inl` of `t` with the counit of the
linear forms applied to its second factor, and of the image under `inr` of `s` with the counit of
`H` applied to its first factor. -/
private theorem map_projLeft_projRight_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (comulOfTensor k H (t ⊗ₜ[k] s)) =
      inl k H (TensorProduct.rid k (Dual k H) ((Dual.counit k H).lTensor (Dual k H) t)) ⊗ₜ[k]
        inr k H (TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H s)) := by
  induction t using TensorProduct.inductionOn with
  | tmul f₂ f₁ =>
    induction s using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.comp_apply, projLeft_inl_mul_inr, projRight_inl_mul_inr, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Dual.counit_apply,
        map_smul, map_smul, map_smul, map_smul]
      rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]

/-- Applying `projRight` to both factors of `comulOfTensor k H (t ⊗ₜ s)` gives `s` times the product
of the counits of the two factors of `t`. -/
private theorem map_projRight_projRight_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (projRight k H) (projRight k H) (comulOfTensor k H (t ⊗ₜ[k] s)) =
      (LinearMap.mul' k k (TensorProduct.map (Dual.counit k H) (Dual.counit k H) t)) • s := by
  induction t using TensorProduct.inductionOn with
  | tmul f₂ f₁ =>
    induction s using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, projRight_inl_mul_inr,
        projRight_inl_mul_inr, TensorProduct.map_tmul, LinearMap.mul'_apply, Dual.counit_apply,
        Dual.counit_apply, TensorProduct.smul_tmul_smul]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂, smul_add]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂, add_smul]

/-- Applying `projLeft` to both factors of `comulOfTensor k H (t ⊗ₜ s)` gives `t` times the product
of the counits of the two factors of `s`. -/
private theorem map_projLeft_projLeft_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (projLeft k H) (projLeft k H) (comulOfTensor k H (t ⊗ₜ[k] s)) =
      (LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k) (A := H))
        (Coalgebra.counit (R := k) (A := H)) s)) • t := by
  induction t using TensorProduct.inductionOn with
  | tmul f₂ f₁ =>
    induction s using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, projLeft_inl_mul_inr,
        projLeft_inl_mul_inr, TensorProduct.map_tmul, LinearMap.mul'_apply,
        TensorProduct.smul_tmul_smul]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂, add_smul]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂, smul_add]

omit [FiniteDimensional k H] in
/-- Applying a linear form `φ` to the second factor of the flip of a two-tensor `t` of linear forms
is applying `φ` to the first factor of `t`. -/
private theorem rid_lTensor_comm (φ : Dual k H →ₗ[k] k) (t : Dual k H ⊗[k] Dual k H) :
    TensorProduct.rid k (Dual k H) (φ.lTensor (Dual k H) (TensorProduct.comm k _ _ t)) =
      TensorProduct.lid k (Dual k H) (φ.rTensor (Dual k H) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

omit [FiniteDimensional k H] in
/-- The product of the counits of the two factors of the flip of a two-tensor `t` of linear forms is
the value of `t` at `1 ⊗ₜ 1`. -/
private theorem mul_map_counit_comm (t : Dual k H ⊗[k] Dual k H) :
    LinearMap.mul' k k (TensorProduct.map (Dual.counit k H) (Dual.counit k H)
      (TensorProduct.comm k _ _ t)) = Dual.dualDistrib k H t (1 ⊗ₜ[k] 1) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      Dual.dualDistrib_tmul, Dual.counit_apply, Dual.counit_apply, mul_comm]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_apply]

omit [FiniteDimensional k H] in
/-- The product of the counits of the two factors of the coproduct of `h` is the counit of `h`. -/
private theorem mul_map_counit_comul (h : H) :
    LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k) (A := H))
      (Coalgebra.counit (R := k) (A := H)) (Coalgebra.comul h)) = Coalgebra.counit (R := k) h := by
  have h1 : ∀ s : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k))
      (Coalgebra.counit (R := k)) s) = Coalgebra.counit (R := k) (TensorProduct.lid k H
        ((Coalgebra.counit (R := k) (A := H)).rTensor H s)) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b => simp
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [h1, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The two projections recover an element of the double from its coproduct:
`x = ∑ (id ⊗ ε) x₁ * (ε ⊗ id) x₂`, a sum of products of a form and an element of `H`. -/
theorem mul_map_projLeft_projRight_comul (x : DrinfeldDouble k H) :
    LinearMap.mul' k (DrinfeldDouble k H)
      (TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (Coalgebra.comul (R := k) x)) = x := by
  refine induction_inl_mul_inr k H (p := fun x => LinearMap.mul' k (DrinfeldDouble k H)
      (TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (Coalgebra.comul (R := k) x)) = x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projLeft_projRight_comulOfTensor, rid_lTensor_comm,
      Dual.lid_rTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
      one_smul, LinearMap.mul'_apply]

/-- The projection of the double onto `H` is compatible with the coproducts. -/
theorem comul_projRight (x : DrinfeldDouble k H) :
    Coalgebra.comul (R := k) (projRight k H x) =
      TensorProduct.map (projRight k H) (projRight k H) (Coalgebra.comul (R := k) x) := by
  refine induction_inl_mul_inr k H (p := fun x => Coalgebra.comul (R := k) (projRight k H x) =
      TensorProduct.map (projRight k H) (projRight k H) (Coalgebra.comul (R := k) x)) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projRight_projRight_comulOfTensor, mul_map_counit_comm,
      Dual.dualDistrib_comul_tmul, mul_one, projRight_inl_mul_inr, map_smul]

/-- The projection of the double onto the linear forms turns the coproduct of the double into the
opposite of the coproduct of the forms. -/
theorem comm_comul_projLeft (x : DrinfeldDouble k H) :
    TensorProduct.comm k _ _ (Dual.comul k H (projLeft k H x)) =
      TensorProduct.map (projLeft k H) (projLeft k H) (Coalgebra.comul (R := k) x) := by
  refine induction_inl_mul_inr k H (p := fun x =>
    TensorProduct.comm k _ _ (Dual.comul k H (projLeft k H x)) =
      TensorProduct.map (projLeft k H) (projLeft k H) (Coalgebra.comul (R := k) x)) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projLeft_projLeft_comulOfTensor, mul_map_counit_comul,
      projLeft_inl_mul_inr, map_smul, map_smul]

/-- The counit of the double is the counit of `H` after the projection onto `H`. -/
theorem counit_projRight (x : DrinfeldDouble k H) :
    Coalgebra.counit (R := k) (projRight k H x) = Coalgebra.counit (R := k) x := by
  refine induction_inl_mul_inr k H (p := fun x =>
    Coalgebra.counit (R := k) (projRight k H x) = Coalgebra.counit (R := k) x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [projRight_inl_mul_inr, map_smul, inl_mul_inr]
    rfl

/-- The counit of the double is the counit of the dual after the projection onto the forms. -/
theorem counit_projLeft (x : DrinfeldDouble k H) :
    Dual.counit k H (projLeft k H x) = Coalgebra.counit (R := k) x := by
  refine induction_inl_mul_inr k H (p := fun x =>
    Dual.counit k H (projLeft k H x) = Coalgebra.counit (R := k) x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [projLeft_inl_mul_inr, map_smul, inl_mul_inr, smul_eq_mul, mul_comm]
    rfl

variable {k H}

/-- The projection onto `H` of a group-like element of the double is group-like. -/
theorem isGroupLikeElem_projRight {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    IsGroupLikeElem k (projRight k H x) where
  counit_eq_one := by rw [counit_projRight, hx.counit_eq_one]
  comul_eq_tmul_self := by rw [comul_projRight, hx.comul_eq_tmul_self, TensorProduct.map_tmul]

/-- The projection onto the linear forms of a group-like element of the double is group-like. -/
theorem isGroupLikeElem_projLeft {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    IsGroupLikeElem k (projLeft k H x) where
  counit_eq_one := (counit_projLeft k H x).trans hx.counit_eq_one
  comul_eq_tmul_self := by
    have h := congrArg (TensorProduct.comm k (Dual k H) (Dual k H)) (comm_comul_projLeft k H x)
    rw [hx.comul_eq_tmul_self, TensorProduct.map_tmul, TensorProduct.comm_tmul] at h
    rw [← h]
    exact ((TensorProduct.comm k (Dual k H) (Dual k H)).symm_apply_apply _).symm

/-- A group-like element of the double is the product of its two projections. -/
theorem inl_projLeft_mul_inr_projRight {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    inl k H (projLeft k H x) * inr k H (projRight k H x) = x := by
  have h := mul_map_projLeft_projRight_comul k H x
  rwa [hx.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    LinearMap.comp_apply] at h

/-- A linear form is group-like in the double exactly when it is group-like in the dual. -/
theorem isGroupLikeElem_inl_iff {β : Dual k H} :
    IsGroupLikeElem k (inl k H β) ↔ IsGroupLikeElem k β := by
  constructor
  · intro h
    have h1 := isGroupLikeElem_projLeft h
    rwa [projLeft_inl] at h1
  · intro hβ
    refine ⟨?_, ?_⟩
    · rw [← counit_projLeft, projLeft_inl]
      exact hβ.counit_eq_one
    · have h1 : Dual.comul k H β = β ⊗ₜ[k] β := hβ.comul_eq_tmul_self
      rw [comul_def, comul_inl, h1, TensorProduct.comm_tmul, TensorProduct.map_tmul]

/-- An element of `H` is group-like in the double exactly when it is group-like in `H`. -/
theorem isGroupLikeElem_inr_iff {a : H} :
    IsGroupLikeElem k (inr k H a) ↔ IsGroupLikeElem k a := by
  constructor
  · intro h
    have h1 := isGroupLikeElem_projRight h
    rwa [projRight_inr] at h1
  · intro ha
    refine ⟨?_, ?_⟩
    · rw [← counit_projRight, projRight_inr]
      exact ha.counit_eq_one
    · rw [comul_def, comul_inr, ha.comul_eq_tmul_self, TensorProduct.map_tmul]

/-- In the double, a group-like element of `H` commutes with a group-like linear form. -/
theorem inr_mul_inl_comm_of_isGroupLikeElem {a : H} (ha : IsGroupLikeElem k a) {β : Dual k H}
    (hβ : IsGroupLikeElem k β) : inr k H a * inl k H β = inl k H β * inr k H a := by
  rw [inr_mul_inl_of_isGroupLikeElem k H ha]
  congr 2
  refine Dual.ext fun y => ?_
  rw [Hopf.translate_apply, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.apply_mul_of_isGroupLikeElem hβ,
    mul_comm (β _) (β y), mul_assoc, ← Dual.apply_mul_of_isGroupLikeElem hβ, ha.antipode_mul_cancel,
    Dual.apply_one_of_isGroupLikeElem hβ, mul_one]

/-- The commutation relation of the double for a group-like linear form `β`:
`(∑ β(h₂) h₁) β = β (∑ β(h₁) h₂)`. -/
theorem inr_mul_inl_of_isGroupLikeElem_dual {β : Dual k H} (hβ : IsGroupLikeElem k β) (h : H) :
    inr k H (TensorProduct.rid k H
        ((Dual.linearEquiv k H β).lTensor H (Coalgebra.comul (R := k) h))) * inl k H β =
      inl k H β * inr k H (TensorProduct.lid k H
        ((Dual.linearEquiv k H β).rTensor H (Coalgebra.comul (R := k) h))) := by
  have h1 := sum_inr_mul_inl_translate k H β (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq
  have h2 : ∀ c : H, Hopf.translate k c 1 β = β c • β := fun c => Dual.ext fun y => by
    rw [Hopf.translate_apply, mul_one, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.smul_apply]
  have h3 : ∀ a : H, Hopf.translate k 1 a β = β a • β := fun a => Dual.ext fun y => by
    rw [Hopf.translate_apply, one_mul, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.smul_apply,
      mul_comm]
  simp only [h2, h3, map_smul, mul_smul_comm, smul_mul_assoc] at h1
  rw [← (ℛ k h).eq]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, Finset.sum_mul, Finset.mul_sum, Dual.linearEquiv_apply, map_smul,
    smul_mul_assoc, mul_smul_comm]
  exact h1

end DrinfeldDouble

section Quasitriangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The image `S(u)` of the Drinfeld element of a universal R-matrix under the antipode is
invertible. -/
theorem IsUniversalRMatrix.isUnit_antipode_drinfeldElement (hR : IsUniversalRMatrix k R) :
    IsUnit (HopfAlgebra.antipode k (drinfeldElement k R)) := by
  have hu := hR.isUnit_drinfeldElement
  refine isUnit_iff_exists.mpr ⟨HopfAlgebra.antipode k (Ring.inverse (drinfeldElement k R)), ?_, ?_⟩
  · rw [← HopfAlgebra.antipode_mul_antidistrib, Ring.inverse_mul_cancel _ hu,
      HopfAlgebra.antipode_one]
  · rw [← HopfAlgebra.antipode_mul_antidistrib, Ring.mul_inverse_cancel _ hu,
      HopfAlgebra.antipode_one]

end Quasitriangular

end Hopf
