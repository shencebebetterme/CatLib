/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:39:50 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingCochain
public import CatLib.GroupTheory.RootableUnits
public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Conjugation of the commutator pairing -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory Subgroup
open scoped IsMulCommutative Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P Q : SubgroupDatum h)

/-- Extend by one outside the domain, as in the double subcategory classification. -/
def pairing (a b : G) : kˣ :=
  if e : a ∈ P.H ∧ b ∈ P.H then
    P.ψ ⟨a,e.1⟩ ⟨b,e.2⟩ / P.ψ ⟨b,e.2⟩ ⟨a,e.1⟩ else 1

omit [Finite G] in
theorem pairing_mem {a b : G} (ha : a ∈ P.H) (hb : b ∈ P.H) :
    P.pairing a b = P.ψ ⟨a,ha⟩ ⟨b,hb⟩ / P.ψ ⟨b,hb⟩ ⟨a,ha⟩ :=
  dite_eq_left ⟨ha,hb⟩

omit [Finite G] in
theorem pairing_skew (a b : G) : (P.pairing b a)⁻¹ = P.pairing a b := by
  by_cases e : a ∈ P.H ∧ b ∈ P.H
  · rw [pairing_mem _ e.2 e.1,pairing_mem _ e.1 e.2,inv_div]
  · rw [pairing,pairing,dite_eq_right e,dite_eq_right (fun w => e w.symm),inv_one]

omit [Finite G] in
theorem pairing_mul (ab : IsMulCommutative P.H) {a b c : G}
    (ha : a ∈ P.H) (hb : b ∈ P.H) (hc : c ∈ P.H) :
    P.pairing a b * P.pairing a c = doubleTheta ω a b c * P.pairing a (b*c) := by
  rw [pairing_mem _ ha hb,pairing_mem _ ha hc,pairing_mem _ ha (P.H.mul_mem hb hc)]
  exact P.law.commutator_mul ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

omit [Finite G] in
theorem pairing_translate (x : G) {a b : G} (ha : a ∈ (P.translated x).H)
    (hb : b ∈ (P.translated x).H) (e : a*b=b*a) :
    doubleTheta ω a b x * P.pairing (rightConjugation x a) (rightConjugation x b) =
      doubleTheta ω a x (rightConjugation x b) * (P.translated x).pairing a b := by
  have eq := conjugationCochain_crossing ω a b x
  rw [rightConjugation_of_commute e] at eq
  let c : P.H := ⟨rightConjugation x a,ha⟩
  let d : P.H := ⟨rightConjugation x b,hb⟩
  rw [pairing_mem _ c.property d.property,pairing_mem _ ha hb]
  change _ * (P.ψ c d / P.ψ d c) = _ *
    (conjugationCochain ω x a b * P.ψ c d / (conjugationCochain ω x b a * P.ψ d c))
  apply Additive.ofMul.injective
  replace eq := congrArg Additive.ofMul eq
  simp only [ofMul_mul,ofMul_div] at eq ⊢
  linear_combination (norm := abel) eq

variable [IsAlgClosed k]

/-- On abelian support the pairing is a complete invariant of the algebra. -/
theorem iso_iff_pairing (ab : IsMulCommutative P.H) :
    Nonempty (P.alg ≅ Q.alg) ↔ P.H = Q.H ∧ P.pairing = Q.pairing := by
  suffices same : ∀ e : P.H = Q.H, Nonempty (P.alg ≅ Q.alg) ↔ P.pairing = Q.pairing from
    ⟨fun w => ⟨subgroup_of_iso w.some,(same (subgroup_of_iso w.some)).mp w⟩,
      fun e => (same e.1).mpr e.2⟩
  intro e
  obtain ⟨H,ψ,hψ⟩ := P
  obtain ⟨L,φ,hφ⟩ := Q
  change H = L at e
  subst L
  change IsMulCommutative H at ab
  rw [GradedVec.SubgroupAlgebra.iso_iff_rescaling H _ h ψ φ hψ hφ,
    hψ.rescaling_iff_commutator hφ]
  constructor
  · intro r
    funext a b
    unfold pairing
    split
    · exact r _ _
    · rfl
  · intro r a b
    have z := congrFun (congrFun r a.val) b.val
    rw [pairing_mem _ a.property b.property,pairing_mem _ a.property b.property] at z
    exact z

theorem scalar_iff_pairing (ab : IsMulCommutative P.H) (x : G) :
    P.ScalarMatch Q x ↔ P.H = (Q.translated x).H ∧ P.pairing = (Q.translated x).pairing := by
  rw [scalar_iff_iso,iso_iff_pairing _ _ ab]

theorem pairing_invariant_iff (ab : IsMulCommutative P.H) (norm : P.H.Normal) :
    IsInvariantProjectiveFamily ω P.H P.H P.pairing ↔ ∀ x, P.ScalarMatch P x := by
  have eq (x : G) : P.H = (P.translated x).H :=
    (normal_iff_map_conj_eq.mp norm x).symm.trans (translated_group P x).symm
  have step {a b : G} (ha : a ∈ P.H) (hb : b ∈ P.H) (x : G) :=
    P.pairing_translate x (eq x ▸ ha : a ∈ (P.translated x).H)
      (eq x ▸ hb : b ∈ (P.translated x).H)
      (congrArg Subtype.val (mul_comm (⟨a,ha⟩ : P.H) ⟨b,hb⟩))
  constructor
  · intro t x
    refine (P.scalar_iff_pairing P ab x).mpr ⟨eq x,?_⟩
    funext a b
    by_cases w : a ∈ P.H ∧ b ∈ P.H
    · have r (y : G) : y*x = x*rightConjugation x y := by simp [rightConjugation,← mul_assoc]
      exact mul_left_cancel ((t.invariant w.1 w.2 (r a) (r b)).symm.trans (step w.1 w.2 x))
    · rw [pairing,pairing,dite_eq_right w,dite_eq_right (by rwa [← eq x])]
  · intro t
    refine ⟨P.pairing_mul ab,?_⟩
    intro a b c d x ha hb p q
    have e := step ha hb x
    have r {y z : G} (w : y*x=x*z) : rightConjugation x y = z := by
      simp [rightConjugation,mul_assoc,w]
    rw [r p,r q,← ((P.scalar_iff_pairing P ab x).mp (t x)).2] at e
    exact e

end CatLib.TwistedGradedVec.SubgroupDatum
