/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:22:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinIsomorphism
public import CatLib.GroupTheory.TwinCochain

/-! # Conjugation of condensable algebras in left-action notation

Gai, Schafer-Nameki and Warman, *Twin Algebras: Condensable Algebras beyond
Anyons*, arXiv:2605.31602, Lemma II.5 and Corollary II.6.

Write aˣ = x⁻¹ax and let Γₓ denote CatLib's conjugation cochain. At the
block xH the multiplication picks up Γₓ(a,b), while the left action of t
on a picks up Γₓ(t,a)/Γₓ(tat⁻¹,t). With CatLib's rightward associator
ω = α⁻¹, this is Γₓ(a,b) = Ωₓ(aˣ,bˣ)⁻¹ for the paper's Ω built from α.
We keep the change of bases c visible so the criterion applies to arbitrary
representatives of the two data.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory

section Coefficients
variable {G U : Type*} [Group G] [CommGroup U] {ω : G → G → G → U}
    (P D : TwistedEtaleDatum ω) {x t a : G}

/-- The left action coefficient εₜ(a) = R(t,tat⁻¹)⁻¹, extended by 1
outside H × F. -/
def leftCoeff (t a : G) : U := (P.transportCoeff t (t*a*t⁻¹))⁻¹

theorem leftCoeff_of_mem (ht : t ∈ P.H) (ha : a ∈ P.F) :
    P.leftCoeff t a = P.ε ⟨t, ht⟩ ⟨a, ha⟩ := by
  rw [leftCoeff, P.transportCoeff_of_mem ht (P.normal ⟨t, ht⟩ ⟨a, ha⟩)]
  rfl

/-- Inverting right transport in degree tat⁻¹ gives the left action on
degree a with correction Γₓ(t,a)/Γₓ(tat⁻¹,t). -/
theorem blockAction_inv_eq_leftCoeff (t a x : G) :
    (P.blockAction (t*a*t⁻¹) t x)⁻¹ =
      conjugationCochain ω x t a / conjugationCochain ω x (t*a*t⁻¹) t *
        P.leftCoeff (rightConjugation x t) (rightConjugation x a) := by
  have e : rightConjugation t (t*a*t⁻¹) = a :=
    rightConjugation_target (inv_mul_cancel_right _ _)
  rw [P.blockAction_eq_conjugationCochain, e, mul_inv, inv_div, map_mul, map_mul, map_inv]
  rfl

private theorem gauge_product_iff (p q c d : U) :
    p * c = d * q ↔ q = c / d * p := by
  rw [div_mul_eq_mul_div, eq_div_iff_mul_eq', mul_comm q, mul_comm c, eq_comm]

private theorem gauge_action_iff (p q c d : U) :
    p * c = d * q ↔ q⁻¹ = d / c * p⁻¹ := by
  rw [gauge_product_iff, ← inv_inj (a := q), mul_inv, inv_div]

variable (n : IsNormalizedAssociator ω)
include n

/-- The product part of a block comparison in the source frame xH and
the target frame H' is the explicit change of cochain γ' = Γₓγˣ/δc. -/
theorem matchesProduct_iff_conjugate_left {S : Subgroup G} (hs : S = P.supportAt x)
    (c : G → U) :
    P.MatchesProduct D x 1 c ↔
      ∀ a ∈ S, ∀ b ∈ S, D.mulCoeff a b =
        c (a*b) / (c a * c b) * conjugationCochain ω x a b *
          P.mulCoeff (rightConjugation x a) (rightConjugation x b) := by
  subst S
  have eq (a b : G) :
      (P.blockProduct a b x * c (a*b) = c a * c b * D.blockProduct a b 1) ↔
        D.mulCoeff a b = c (a*b) / (c a * c b) * conjugationCochain ω x a b *
          P.mulCoeff (rightConjugation x a) (rightConjugation x b) := by
    rw [D.blockProduct_at_one n, gauge_product_iff, blockProduct, mul_assoc (c (a*b) / _)]
  exact ⟨fun m a ha b hb => (eq a b).mp (m ha hb),
    fun m a b ha hb => (eq a b).mpr (m a ha b hb)⟩

/-- The action equation at tat⁻¹, expressed in terms of εₜ(a). -/
theorem blockAction_iff_conjugate_left (x t a : G) (c : G → U) :
    (P.blockAction (t*a*t⁻¹) t x * c (rightConjugation t (t*a*t⁻¹)) =
      c (t*a*t⁻¹) * D.blockAction (t*a*t⁻¹) t 1) ↔
    D.leftCoeff t a =
      c (t*a*t⁻¹) / c a * conjugationCochain ω x t a / conjugationCochain ω x (t*a*t⁻¹) t *
        P.leftCoeff (rightConjugation x t) (rightConjugation x a) := by
  have e : rightConjugation t (t*a*t⁻¹) = a :=
    rightConjugation_target (inv_mul_cancel_right _ _)
  rw [e, D.blockAction_identity n, gauge_action_iff, P.blockAction_inv_eq_leftCoeff,
    mul_div_assoc, mul_assoc (c (t*a*t⁻¹) / c a)]
  rfl

/-- For fixed conjugator x and gauge c, the two scalar equations of
Lemma II.5 are equivalent to the block embedding conditions. -/
theorem blockEmbedding_iff_conjugate_left
    (st : D.H = P.stabilizerAt x) (su : D.F = P.supportAt x) (c : G → U) :
    P.BlockEmbedding D x 1 c ↔
      (∀ a ∈ D.F, ∀ b ∈ D.F, D.mulCoeff a b =
        c (a*b) / (c a * c b) * conjugationCochain ω x a b *
          P.mulCoeff (rightConjugation x a) (rightConjugation x b)) ∧
      (∀ t ∈ D.H, ∀ a ∈ D.F, D.leftCoeff t a =
        c (t*a*t⁻¹) / c a * conjugationCochain ω x t a / conjugationCochain ω x (t*a*t⁻¹) t *
          P.leftCoeff (rightConjugation x t) (rightConjugation x a)) := by
  rw [← P.matchesProduct_iff_conjugate_left D n su]
  constructor
  · intro e
    refine ⟨e.product, fun t ht a ha => ?_⟩
    have hz : t*a*t⁻¹ ∈ D.F := D.normal ⟨t,ht⟩ ⟨a,ha⟩
    rw [su] at hz
    exact (P.blockAction_iff_conjugate_left D n x t a c).mp
      (e.action hz (by rw [D.stabilizerAt_one]; exact ht))
  · rintro ⟨prod, act⟩
    refine ⟨by rw [D.stabilizerAt_one, st], by rw [D.supportAt_one, su], prod, ?_⟩
    intro a t ha ht
    rw [D.stabilizerAt_one] at ht
    have hz : a ∈ D.F := by rw [su]; exact ha
    have eq := (P.blockAction_iff_conjugate_left D n x t (rightConjugation t a) c).mpr
      (act t ht _ (D.conjugate_mem hz ht))
    rw [show t * rightConjugation t a * t⁻¹ = a by simp [rightConjugation, mul_assoc]] at eq
    exact eq

end Coefficients

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P D : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Lemma II.5 in left-action notation. The same x conjugates H and F,
and the same gauge c compares γ and ε after twisting by Γₓ. -/
theorem iso_iff_conjugate_left : Nonempty (P.algebra h n ≅ D.algebra h n) ↔
    ∃ (x : G) (c : G → ℂˣ), D.H = P.stabilizerAt x ∧ D.F = P.supportAt x ∧
      (∀ a ∈ D.F, ∀ b ∈ D.F, D.mulCoeff a b =
        c (a*b) / (c a * c b) * conjugationCochain ω x a b *
          P.mulCoeff (rightConjugation x a) (rightConjugation x b)) ∧
      (∀ t ∈ D.H, ∀ a ∈ D.F, D.leftCoeff t a =
        c (t*a*t⁻¹) / c a * conjugationCochain ω x t a / conjugationCochain ω x (t*a*t⁻¹) t *
          P.leftCoeff (rightConjugation x t) (rightConjugation x a)) := by
  rw [P.iso_iff_conjugate D h n]
  exact exists_congr fun _ => exists_congr fun c =>
    and_congr_right fun st => and_congr_right fun su =>
      P.blockEmbedding_iff_conjugate_left D n st su c

/-- Unitary version of Lemma II.5. When ω, γ and ε are circle-valued,
the comparison gauge c : G → ℂˣ can be chosen with |c(a)| = 1 for all a. -/
theorem iso_iff_unitary_conjugate_left (u : IsUnitaryAssociator ω)
    (p : P.IsUnitary) (d : D.IsUnitary) : Nonempty (P.algebra h n ≅ D.algebra h n) ↔
    ∃ (x : G) (c : G → ℂˣ), (∀ a, ‖(c a : ℂ)‖ = 1) ∧
      D.H = P.stabilizerAt x ∧ D.F = P.supportAt x ∧
      (∀ a ∈ D.F, ∀ b ∈ D.F, D.mulCoeff a b =
        c (a*b) / (c a * c b) * conjugationCochain ω x a b *
          P.mulCoeff (rightConjugation x a) (rightConjugation x b)) ∧
      (∀ t ∈ D.H, ∀ a ∈ D.F, D.leftCoeff t a =
        c (t*a*t⁻¹) / c a * conjugationCochain ω x t a / conjugationCochain ω x (t*a*t⁻¹) t *
          P.leftCoeff (rightConjugation x t) (rightConjugation x a)) := by
  rw [P.iso_iff_unitary_conjugate D h n u p d]
  exact exists_congr fun _ => exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun st => and_congr_right fun su =>
      P.blockEmbedding_iff_conjugate_left D n st su c

/-- Corollary II.6. When F = H and F' = H', the two Lagrangian
algebras are isomorphic iff H' = xHx⁻¹ and γ' = Γₓγˣ/δc on H' × H'.
Braided commutativity determines the action from γ. -/
theorem lagrangian_iso_iff_conjugate_left (p : P.F = P.H) (d : D.F = D.H) :
    Nonempty (P.algebra h n ≅ D.algebra h n) ↔
      ∃ (x : G) (c : G → ℂˣ), D.H = P.stabilizerAt x ∧
        ∀ a ∈ D.H, ∀ b ∈ D.H, D.mulCoeff a b =
          c (a*b) / (c a * c b) * conjugationCochain ω x a b *
            P.mulCoeff (rightConjugation x a) (rightConjugation x b) := by
  rw [P.lagrangian_iso_iff_conjugate D h n p d]
  refine exists_congr fun x => exists_congr fun c => and_congr_right fun st => ?_
  have su : D.H = P.supportAt x := by rw [st, supportAt, stabilizerAt, p]
  exact P.matchesProduct_iff_conjugate_left D n su c

/-- In Corollary II.6, circle-valued data admit a circle-valued
comparison cochain c on G. Only the multiplication equation remains. -/
theorem lagrangian_iso_iff_unitary_conjugate_left (u : IsUnitaryAssociator ω)
    (p : P.IsUnitary) (d : D.IsUnitary) (hp : P.F = P.H) (hd : D.F = D.H) :
    Nonempty (P.algebra h n ≅ D.algebra h n) ↔
      ∃ (x : G) (c : G → ℂˣ), (∀ a, ‖(c a : ℂ)‖ = 1) ∧ D.H = P.stabilizerAt x ∧
        ∀ a ∈ D.H, ∀ b ∈ D.H, D.mulCoeff a b =
          c (a*b) / (c a * c b) * conjugationCochain ω x a b *
            P.mulCoeff (rightConjugation x a) (rightConjugation x b) := by
  constructor
  · intro i
    obtain ⟨x, c, norm, st, su, e⟩ := (P.iso_iff_unitary_conjugate D h n u p d).mp i
    exact ⟨x, c, norm, st, (P.matchesProduct_iff_conjugate_left D n
      (hd.symm.trans su) c).mp e.product⟩
  · rintro ⟨x, c, _, st, prod⟩
    exact (P.lagrangian_iso_iff_conjugate_left D h n hp hd).mpr ⟨x, c, st, prod⟩

/-- Proposition II.11 in the paper's left-action notation. In (II.36) extend
the support F and in (II.37) restrict the stabilizer H. In each case equality
of γ on F × F and of ε on H' × F gives a proper algebra embedding. -/
theorem lt_of_restriction_left
    (step : (P.H = D.H ∧ P.F < D.F) ∨ (D.H < P.H ∧ P.F = D.F))
    (prod : ∀ a ∈ P.F, ∀ b ∈ P.F, P.mulCoeff a b = D.mulCoeff a b)
    (act : ∀ t ∈ D.H, ∀ a ∈ P.F, P.leftCoeff t a = D.leftCoeff t a) :
    P.algebraClass h n < D.algebraClass h n := by
  have sub : D.H ≤ P.H := step.elim (fun e => e.1.ge) (fun e => e.1.le)
  refine P.lt_of_restriction D h n step (fun a b ha hb => prod a ha b hb) ?_
  intro t a ht ha
  have eq := act t ht _ (P.conjugate_mem ha (sub ht))
  rwa [leftCoeff,leftCoeff,show t * rightConjugation t a * t⁻¹ = a by
    simp [rightConjugation,mul_assoc],inv_inj] at eq

end CatLib.TwistedEtaleDatum
