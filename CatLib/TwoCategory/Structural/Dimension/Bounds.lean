/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:15:13 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Basic

/-! # Bounds on every conjugate of the higher dimension

Each component contributes a number in `(0, 1]` under every complex
embedding of the algebraic part of `k`. The upper bound on the sum is
therefore the number of components. Equality holds precisely when every
simple object has just one simple loop up to isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- The reciprocal of the dimension of a loop category is at most
one in every embedding, and strictly smaller unless the dimension is one. -/
theorem componentWeight_bound (c : Components k B) :
    ∃ m : (componentDim k c)⁻¹ ∈ algebraicClosure ℚ k,
      ∀ σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (componentDim k c ≠ 1 → t < 1) ∧
          σ ⟨(componentDim k c)⁻¹, m⟩ = (t : ℂ) := by
  induction c using Quotient.inductionOn with
  | _ X =>
    let := X.property
    rw [show componentDim k ⟦X⟧ = loopDim k X.1 from componentDim_componentOf k X.1]
    let := endFusion k X.val
    let d := loopDim k X.val
    have sub : ∃ m : d - 1 ∈ algebraicClosure ℚ k, ∀ σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
        ∃ t : ℝ, 0 ≤ t ∧ (Nontrivial (SimpleClass (X.val ⟶ X.val)) → 0 < t) ∧
          σ ⟨d - 1, m⟩ = (t : ℂ) :=
      FusionCategory.intrinsicDim_sub_one k (X.val ⟶ X.val)
    obtain ⟨m, p⟩ := sub
    let a : algebraicClosure ℚ k := ⟨d - 1, m⟩
    have val : ((a + 1 : algebraicClosure ℚ k) : k) = d := sub_add_cancel d 1
    have mem : d⁻¹ ∈ algebraicClosure ℚ k := by
      rw [← val]
      exact (algebraicClosure ℚ k).inv_mem (a + 1).property
    refine ⟨mem, fun σ => ?_⟩
    obtain ⟨r, hr, hstrict, eq⟩ := p σ
    have le : 1 ≤ r + 1 := le_add_of_nonneg_left hr
    refine ⟨(r + 1)⁻¹, inv_pos.mpr (zero_lt_one.trans_le le), inv_le_one_of_one_le₀ le, ?_, ?_⟩
    · intro h
      have e : ¬ Subsingleton (SimpleClass (X.val ⟶ X.val)) :=
        fun s => h ((loopDim_eq_one_iff k X.val).mpr s)
      exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (hstrict (not_subsingleton_iff_nontrivial.mp e)))
    · have he : (⟨d⁻¹, mem⟩ : algebraicClosure ℚ k) = (a + 1)⁻¹ :=
        Subtype.ext (congrArg Inv.inv val.symm)
      change σ ⟨d⁻¹, mem⟩ = _
      rw [he, map_inv₀, map_add, map_one, show σ a = (r : ℂ) from eq]
      simp

variable (B) [Finite (Components k B)]

/-- When every component has the same global loop dimension `d`,
the sum reduces to the component count divided by `d`. -/
theorem dimension_of_constant (d : k)
    (h : ∀ X : B, ∀ [_s : SimpleObject X], loopDim k X = d) :
    dimension k B = (Nat.card (Components k B) : k) / d := by
  have hd (c : Components k B) : componentDim k c = d := by
    induction c using Quotient.inductionOn with
    | _ X =>
      let := X.property
      exact (componentDim_componentOf k X.1).trans (h X.1)
  let := Fintype.ofFinite (Components k B)
  simp [dimension_eq_sum, hd, Nat.card_eq_fintype_card, div_eq_mul_inv]

/-- A rank-one loop category at every simple makes every weight equal to one. -/
theorem dimension_eq_card (h : ∀ X : B, SimpleObject X → Subsingleton (SimpleClass (X ⟶ X))) :
    dimension k B = Nat.card (Components k B) := by
  rw [dimension_of_constant k B 1 (fun X s => (loopDim_eq_one_iff k X).mpr (h X s)), div_one]

/-- The number of components bounds every conjugate. The inequality
is strict in all embeddings if any simple admits a nonidentity simple loop. -/
theorem dimension_bound :
    ∃ m : dimension k B ∈ algebraicClosure ℚ k,
      ∀ σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ Nat.card (Components k B) ∧
          ((∃ X : B, SimpleObject X ∧ Nontrivial (SimpleClass (X ⟶ X))) →
            t < Nat.card (Components k B)) ∧
          σ ⟨dimension k B, m⟩ = (t : ℂ) := by
  let := Fintype.ofFinite (Components k B)
  choose m p using fun c : Components k B => componentWeight_bound k c
  let a (c : Components k B) : algebraicClosure ℚ k := ⟨(componentDim k c)⁻¹, m c⟩
  let z := ∑ c, a c
  have val : (z : k) = dimension k B := by simp [z, a, dimension_eq_sum]
  have mem : dimension k B ∈ algebraicClosure ℚ k := val ▸ z.property
  refine ⟨mem, fun σ => ?_⟩
  choose t ht hle hlt eq using fun c => p c σ
  have card : (Nat.card (Components k B) : ℝ) = ∑ _c : Components k B, (1 : ℝ) := by
    simp [Nat.card_eq_fintype_card]
  refine ⟨∑ c, t c, Finset.sum_nonneg (fun c _ => (ht c).le), ?_, ?_, ?_⟩
  · rw [card]
    exact Finset.sum_le_sum (fun c _ => hle c)
  · rintro ⟨X, hs, hn⟩
    rw [card]
    apply Finset.sum_lt_sum (fun c _ => hle c)
    refine ⟨componentOf k X, Finset.mem_univ _, hlt _ (fun one => ?_)⟩
    rw [componentDim_componentOf] at one
    exact (not_subsingleton_iff_nontrivial.mpr hn) ((loopDim_eq_one_iff k X).mp one)
  · rw [show (⟨_, mem⟩ : algebraicClosure ℚ k) = z from Subtype.ext val.symm]
    simp only [z, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => eq c

/-- The upper bound is attained exactly for rank-one simple loop categories. -/
theorem dimension_eq_card_iff :
    dimension k B = Nat.card (Components k B) ↔
      ∀ X : B, SimpleObject X → Subsingleton (SimpleClass (X ⟶ X)) := by
  refine ⟨fun he X s => ?_, dimension_eq_card k B⟩
  by_contra! hn
  obtain ⟨m,p⟩ := dimension_bound k B
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨t,_,_,strict,eq⟩ := p σ
  have e : (⟨_,m⟩ : algebraicClosure ℚ k) = Nat.card (Components k B) :=
    Subtype.ext (by simpa using he)
  rw [e, map_natCast, ← Complex.ofReal_natCast] at eq
  exact (strict ⟨X,s,hn⟩).ne (Complex.ofReal_injective eq.symm)

end CatLib.TwoCategory
