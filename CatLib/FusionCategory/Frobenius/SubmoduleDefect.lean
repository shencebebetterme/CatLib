/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:32:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdditionDefect
public import CatLib.FusionCategory.Frobenius.AdditionSequence

/-! # The two orders of filtration on a vector space

All four subspaces carry the restriction of the same ambient norm.
For the reference norm the two filtrations split simultaneously, so
addition realizes its quotient norm. This gives the determinant square
on each multiplicity space in §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d d₀ : Basis ι k V)
    (A B : Submodule k V)

def restrictionBasis : Basis (Fin (finrank k A)) k A :=
  (InducedBases.exists_of_exact hv A.subtype_injective (LinearMap.exact_subtype_mkQ A)
    A.mkQ_surjective d).choose

omit [DecidableEq ι] in
theorem restrictionBasis_norm (x : A) :
    coordSupNorm v (restrictionBasis v hv d A) x = coordSupNorm v d (x : V) :=
  (InducedBases.exists_of_exact hv A.subtype_injective (LinearMap.exact_subtype_mkQ A)
    A.mkQ_surjective d).choose_spec.choose_spec.restrict x

/-- Difference of determinant values on the restricted spaces. -/
def restrictedChange : ℝ :=
  detValue v (restrictionBasis v hv d A) (restrictionBasis v hv d₀ A)

/-- The reference norm on the join is the quotient from addition. -/
def SplitsSum : Prop :=
  ∀ z : ↥(A ⊔ B), ∃ y : A × B, addition A B y = z ∧
    max (coordSupNorm v d₀ (y.1 : V)) (coordSupNorm v d₀ (y.2 : V)) ≤
      coordSupNorm v d₀ (z : V)

local notation "r" => restrictionBasis v hv
local notation "Δ" => restrictedChange v hv d d₀

omit [DecidableEq ι] in
theorem addition_induced (h : SplitsSum v d₀ A B) :
    InducedBases v (signedDiagonal A B) (addition A B)
      ((r d₀ A).prod (r d₀ B)) (r d₀ (A ⊓ B)) (r d₀ (A ⊔ B)) := by
  have h₁ := restrictionBasis_norm v hv d₀ A
  have h₂ := restrictionBasis_norm v hv d₀ B
  constructor
  · intro x
    rw [restrictionBasis_norm, signedDiagonal_isometry v A B d₀ _ _ h₁ h₂]
  · intro y
    rw [restrictionBasis_norm]
    exact addition_contractive v hv A B d₀ _ _ h₁ h₂ y
  · intro z
    obtain ⟨y, hy, hz⟩ := h z
    exact ⟨y, hy, by rw [coordSupNorm_prod, h₁, h₂, restrictionBasis_norm]; exact hz⟩

omit [DecidableEq ι] in
/-- The entire defect is the determinant difference between the
restricted and addition-quotient norms on the join. -/
theorem restrictedChange_defect (h : SplitsSum v d₀ A B) :
    ∃ q : Basis (Fin (finrank k ↥(A ⊔ B))) k ↥(A ⊔ B),
      InducedBases v (signedDiagonal A B) (addition A B)
        ((r d A).prod (r d B)) (r d (A ⊓ B)) q ∧
      0 ≤ detValue v (r d (A ⊔ B)) q ∧
      Δ (A ⊔ B) + Δ (A ⊓ B) - Δ A - Δ B = detValue v (r d (A ⊔ B)) q := by
  have h₁ := restrictionBasis_norm v hv d A
  have h₂ := restrictionBasis_norm v hv d B
  obtain ⟨q, hq, hn, he⟩ := addition_defect v hv (signedDiagonal A B) (addition A B)
    (signedDiagonal_injective A B) (signedDiagonal_addition_exact A B) (addition_surjective A B)
    (r d A) (r d B) (r d (A ⊓ B)) (r d (A ⊔ B))
    (fun x ↦ by rw [restrictionBasis_norm, signedDiagonal_isometry v A B d _ _ h₁ h₂])
    (fun y ↦ by rw [restrictionBasis_norm]; exact addition_contractive v hv A B d _ _ h₁ h₂ y)
  exact ⟨q, hq, hn, he _ _ _ _ (addition_induced v hv d₀ A B h)⟩

/-- An actual pair of subspaces gives the four-piece table, including
the sign of its defect. -/
def FiltrationSquare.ofSubmodules (h : SplitsSum v d₀ A B) : FiltrationSquare where
  ambient := detValue v d d₀
  left := Δ A
  right := Δ B
  join := Δ (A ⊔ B)
  meet := Δ (A ⊓ B)
  nonneg := by
    obtain ⟨q, _, hn, he⟩ := restrictedChange_defect v hv d d₀ A B h
    exact hn.trans_eq he.symm

end CatLib.Frobenius
