/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:28:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.ExactSequence.Dimension

/-! # Subadditive dimension functions on transitive module categories

The maximum of the ratio to an additive positive eigenfunction is attained
on a simple. Every subquotient of its orbit then attains the same ratio.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Every nonzero object generates under action and subquotients. -/
def TransitiveAction (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
    [Abelian M] [MonoidalLeftAction C M] : Prop :=
  ∀ m : M, ¬ IsZero m → IsDominant (actionRight C m)

namespace ModuleWeight

variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C]
    [Category* M] [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

structure Subadditive (C : Type*) [Category* C] [FiniteTensorCategory k C]
    [MonoidalLeftAction C M] (w : M → ℝ) : Prop where
  iso : ∀ {m n}, (m ≅ n) → w m = w n
  zero : ∀ {m}, IsZero m → w m = 0
  le : ∀ S : ShortComplex M, S.ShortExact → w S.X₂ ≤ w S.X₁ + w S.X₃
  act : ∀ (X : C) (m : M), w (X ⊙ₗ m) = fpDim k X * w m

structure Positive (C : Type*) [Category* C] [FiniteTensorCategory k C]
    [MonoidalLeftAction C M] (d : M → ℝ) : Prop extends Subadditive k C d where
  pos : ∀ {m}, ¬ IsZero m → 0 < d m
  add : ∀ S : ShortComplex M, S.ShortExact → d S.X₂ = d S.X₁ + d S.X₃

variable {k} {w d : M → ℝ} (a : Subadditive k C w) (b : Positive k C d)

omit [FiniteAbelianCategory k M] in
include a b in
private theorem bound (c : ℝ) (s : ∀ j : SimpleClass M, w j.rep ≤ c * d j.rep)
    (m : M) : w m ≤ c * d m := by
  obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) m
  induction t with
  | @zero Z z => simp only [a.zero z,b.zero z,mul_zero,le_refl]
  | snoc S h simple _ ih =>
    rw [b.add S h,mul_add]
    refine (a.le S h).trans (add_le_add ih ?_)
    let e := SimpleClass.repOfIso S.X₃
    rw [← a.iso e,← b.iso e]
    exact s _

include a b in
theorem proportional (tr : TransitiveAction C M) :
    ∃ c : ℝ, ∀ m : M, w m = c * d m := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  cases isEmpty_or_nonempty (SimpleClass M) with
  | inl empty =>
    refine ⟨0,fun m => le_antisymm (bound a b 0 (fun i => isEmptyElim i) m) ?_⟩
    obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) m
    cases t with
    | zero z => simp [a.zero z]
    | snoc S _ simple _ => exact isEmptyElim (SimpleClass.of S.X₃)
  | inr ne =>
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j : SimpleClass M => w j.rep / d j.rep)
      Finset.univ_nonempty
    let c := w i.rep / d i.rep
    have pos (j : SimpleClass M) : 0 < d j.rep := b.pos (Simple.not_isZero _)
    have ub := bound a b c fun j => (div_le_iff₀ (pos j)).mp (hi j (Finset.mem_univ _))
    have ends (S : ShortComplex M) (h : S.ShortExact) (e : w S.X₂ = c * d S.X₂) :
        w S.X₁ = c * d S.X₁ ∧ w S.X₃ = c * d S.X₃ := by
      have u := a.le S h
      rw [e,b.add S h,mul_add] at u
      constructor <;> linarith [ub S.X₁,ub S.X₃]
    refine ⟨c,fun m => ?_⟩
    obtain ⟨X,T,f,g,hf,hg⟩ := tr i.rep (Simple.not_isZero _) m
    have eq : w (X ⊙ₗ i.rep) = c * d (X ⊙ₗ i.rep) := by
      have e : w i.rep = c * d i.rep := (div_mul_cancel₀ _ (pos i).ne').symm
      rw [a.act,b.act,e]
      ring
    have s := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) hf
      (inferInstanceAs (Epi (cokernel.π f)))
    have t := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact g)
      (inferInstanceAs (Mono (kernel.ι g))) hg
    exact (ends _ t (ends _ s eq).1).2

end ModuleWeight
end CatLib
