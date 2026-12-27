/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.RepresentationTheory.Projective.FiniteImage
public import CatLib.NumberTheory.Habiro.Norm

/-! # Small-level finiteness from closing pairings
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open HabiroRing
variable {r : ℕ} {a b : ℂ}

/-- Squared lengths of the closing brackets at the small parameters.
At four the number of components is bounded. At six the exponent of
three can vary without a bound. -/
def SmallBracketNorm (r B : ℕ) (z : ℂ) : Prop :=
  (r = 3 ∧ ‖z‖ ^ 2 = 1) ∨
  (r = 4 ∧ (z = 0 ∨ ∃ m ≤ B, ‖z‖ ^ 2 = (2 : ℝ) ^ m)) ∨
  (r = 6 ∧ ∃ m : ℕ, ‖z‖ ^ 2 = (3 : ℝ) ^ m)

theorem SmallBracketNorm.eval_transfer [NeZero r] (ha : IsPrimitiveRoot a r)
    (hb : IsPrimitiveRoot b r) (x : HabiroRing ℤ) {j B : ℕ}
    (h : SmallBracketNorm j B (eval b (hb.isOfFinOrder (NeZero.ne r)) x)) :
    SmallBracketNorm j B (eval a (ha.isOfFinOrder (NeZero.ne r)) x) := by
  have tr := fun c : ℤ => norm_sq_eval_eq_int hb ha x (c := c)
  rcases h with ⟨h,e⟩|⟨h,e|⟨m,hm,e⟩⟩|⟨h,m,e⟩
  · exact .inl ⟨h,by simpa using tr 1 (by simpa using e)⟩
  · exact .inr (.inl ⟨h,.inl (by simpa using tr 0 (by simp [e]))⟩)
  · exact .inr (.inl ⟨h,.inr ⟨m,hm,by simpa using tr (2^m) (by simpa using e)⟩⟩)
  · exact .inr (.inr ⟨h,m,by simpa using tr (3^m) (by simpa using e)⟩)

variable {G : Type*} [Group G] {ψ : G → G → ℂˣ} (X : ProjectiveRep ψ)
    {S : Set X.V} {Λ : Set (X.V →ₗ[ℂ] ℂ)}

/-- Finite projective image at r = 3, 4 and 6 from closing brackets.
Each coefficient can be evaluated at one primitive root and its squared
length computed at another. Only at six do we use preservation of the
set of states. The geometric bracket formula is an input. -/
theorem finite_image_of_small_brackets [NeZero r] (ha : IsPrimitiveRoot a (4*r))
    (hb : IsPrimitiveRoot b (4*r))
    (hS : Submodule.span ℂ S = ⊤)
    (hΛ : ∀ v, (∀ ℓ ∈ Λ, ℓ v = 0) → v = 0)
    (T : G → (X.V ≃ₗ[ℂ] X.V)) (hT : ∀ g, ∃ c : ℂˣ, ∀ x, T g x = (c : ℂ) • X.ρ g x)
    (hs : r = 6 → ∀ g, T g '' S = S)
    (h : ∀ x ∈ S, ∀ ℓ ∈ Λ, ∃ B : ℕ, ∀ g, ∃ f : HabiroRing ℤ,
      ℓ (T g x) = eval a (ha.isOfFinOrder (NeZero.ne (4*r))) f ∧
      SmallBracketNorm r B (eval b (hb.isOfFinOrder (NeZero.ne (4*r))) f)) :
    (Set.range (X.conjugation X)).Finite := by
  have H (x) (hx : x ∈ S) (ℓ) (hℓ : ℓ ∈ Λ) : ∃ B, ∀ g,
      ℓ (T g x) ∈ CyclotomicMean.R (4*r) ∧ SmallBracketNorm r B (ℓ (T g x)) := by
    obtain ⟨B,hB⟩ := h x hx ℓ hℓ
    refine ⟨B, fun g => ?_⟩
    obtain ⟨f,hf,he⟩ := hB g
    rw [hf]
    exact ⟨eval_mem_cyclotomic ha.pow_eq_one f, SmallBracketNorm.eval_transfer ha hb f he⟩
  by_cases h6 : r = 6
  · refine X.finite_image_of_cyclotomic_norm_sq_pow (NeZero.pos (4*r)) (p := 3)
      (by decide) hS hΛ (fun g => ⟨T g, hs h6 g, hT g⟩) ?_
    intro x hx ℓ hℓ
    obtain ⟨y,hy,rfl⟩ := (show x ∈ T 1 '' S by rwa [hs h6])
    obtain ⟨_,hB⟩ := H y hy ℓ hℓ
    obtain ⟨hm,he⟩ := hB 1
    exact ⟨hm,by simpa [SmallBracketNorm,h6] using he⟩
  refine X.finite_image_of_cyclotomic_norm_sq_le (NeZero.pos (4*r)) hS hΛ T hT ?_
  intro x hx ℓ hℓ
  obtain ⟨B,hB⟩ := H x hx ℓ hℓ
  refine ⟨2^B, fun g => ?_⟩
  obtain ⟨hm,he⟩ := hB g
  refine ⟨hm,?_⟩
  rcases he with ⟨_,e⟩|⟨_,e|⟨m,hm,e⟩⟩|⟨e,_⟩
  · exact ⟨1,by simpa using e,by simpa using one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := B)⟩
  · exact ⟨0,by simp [e],by simp⟩
  · exact ⟨2^m,by simpa using e,by push_cast; exact pow_le_pow_right₀ (by norm_num) hm⟩
  · exact (h6 e).elim

end CatLib.SlTwo
