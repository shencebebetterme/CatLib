/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:36 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AffineCocycle
public import CatLib.RepresentationTheory.Projective.MinimalPairing

/-! # The transitive affine character action

Translation of a chosen projective character is constant on fibers
contained in inertia cosets. When the index of inertia is the order
of the normal subgroup, independence of ordinary characters forces
surjectivity. The resulting action on the dual is transitive.
-/

@[expose] public section
namespace CatLib

open groupCohomology

/-- Twist an action by a multiplicative 1-cocycle. -/
@[instance_reducible] def affineMulAction {Q M : Type*} [Group Q] [CommGroup M]
    [MulDistribMulAction Q M] {f : Q → M} (c : IsMulCocycle₁ f) : MulAction Q M where
  smul g x := g • x * f g
  one_smul x := by change (1 : Q) • x * f 1 = x; rw [one_smul, map_one_of_isMulCocycle₁ c, mul_one]
  mul_smul g h x := by
    change (g*h) • x * f (g*h) = g • (h • x * f h) * f g
    rw [mul_smul, c g h, smul_mul', mul_assoc]

namespace ProjectiveRep

open Subgroup

variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ}
  {A : Subgroup G} [A.Normal] (X : ProjectiveRep ψ) [Nontrivial X.V]
  {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
  (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)

local notation "Q" => G ⧸ centralizer (A : Set G)

/-- The affine action on the character group obtained by taking the
projective character χ as origin. -/
@[instance_reducible] def affineAction (X : ProjectiveRep ψ) [Nontrivial X.V]
    (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
    (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z) :
    MulAction (Q) (A →* kˣ) := by
  letI := characterAction A k
  exact affineMulAction (X.affineTranslation_cocycle mul cent)

variable [Finite G] (J : Subgroup G) (size : J.index = Nat.card A)
  (stab : ∀ g, X.characterTranslation mul g = 1 → g ∈ J)

omit [Finite G] in
include stab in
/-- Equal translations give the same coset of the stabilizer. -/
theorem characterTranslation_coset_eq {g h : G}
    (e : X.characterTranslation mul g = X.characterTranslation mul h) :
    (g : G ⧸ J) = h := by
  apply QuotientGroup.eq.mpr
  apply stab
  apply MonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := (MulAut.conjNormal g⁻¹ : MulAut A).surjective a
  have coeff := X.characterTranslation_mul mul g (g⁻¹*h) b
  rw [mul_inv_cancel_left, ← show X.characterTranslation mul g = X.characterTranslation mul h
    from e] at coeff
  exact mul_right_cancel (coeff.symm.trans (one_mul _).symm)

include size stab in
/-- The inertia index and independence of distinct characters show
that every ordinary character occurs as a translation. -/
theorem characterTranslation_surjective : Function.Surjective (X.characterTranslation mul) := by
  classical
  let t := X.characterTranslation mul
  intro l
  by_contra missing
  let f : Option (G ⧸ J) → A →* kˣ
    | none => l
    | some x => t (Quotient.out x)
  have inj : Function.Injective f := by
    rintro (_|x) (_|y) e
    · rfl
    · exact (missing ⟨_, e.symm⟩).elim
    · exact (missing ⟨_, e⟩).elim
    · apply congrArg some
      have h := X.characterTranslation_coset_eq mul J stab (g := Quotient.out x)
        (h := Quotient.out y) e
      exact (Quotient.out_eq' x).symm.trans (h.trans (Quotient.out_eq' y))
  have bound := card_le_index_of_characters f inj ⊥ (fun _ => bot_le)
  rw [index_bot, ← size] at bound
  let := Fintype.ofFinite (G ⧸ J)
  rw [J.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card] at bound
  exact Nat.not_succ_le_self _ bound

include size stab in
/-- The quotient acts transitively on the dual via translations of
the chosen projective character. -/
theorem affineAction_transitive :
    @MulAction.IsPretransitive (Q) (A →* kˣ) (X.affineAction mul cent).toSMul := by
  let := X.affineAction mul cent
  have reach (l : A →* kˣ) : ∃ q : Q, q • (1 : A →* kˣ) = l := by
    obtain ⟨g, rfl⟩ := X.characterTranslation_surjective mul J size stab l
    refine ⟨QuotientGroup.mk' _ g, ?_⟩
    exact one_mul (X.characterTranslation mul g)
  constructor
  intro l r
  obtain ⟨g, rfl⟩ := reach l
  obtain ⟨h, rfl⟩ := reach r
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

end ProjectiveRep
end CatLib
