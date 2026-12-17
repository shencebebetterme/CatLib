/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:41:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CommutatorPairing

/-! # Admissible pairs up to module equivalence and alternating triples -/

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
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}
variable [IsAlgClosed k]

theorem Admissible.family (s : P.Admissible) :
    IsInvariantProjectiveFamily ω P.H P.H P.pairing :=
  (P.pairing_invariant_iff s.abelian s.normal).mpr fun x => (s.invariant x).scalar

def Admissible.triple (s : P.Admissible) : DoubleTriple ω where
  K := P.H
  H := P.H
  B := P.pairing
  normalK := s.normal
  normalH := s.normal
  commute := by
    let := s.abelian
    intro a b ha hb
    exact congrArg Subtype.val (mul_comm (⟨a,ha⟩ : P.H) ⟨b,hb⟩)
  outside e := dite_eq_right e
  rows := s.family
  columns := by
    have e : (fun a b => (P.pairing b a)⁻¹) = P.pairing :=
      funext fun a => funext fun b => P.pairing_skew a b
    rw [e]
    exact s.family

theorem Admissible.alternating (s : P.Admissible) : s.triple.Alternating := by
  refine ⟨DoubleTriple.ext rfl rfl (funext fun a => funext fun b => P.pairing_skew a b),
    fun a ha => ?_⟩
  change P.pairing a a = 1
  rw [pairing_mem _ ha ha,div_self']

variable [CharZero k]

theorem Admissible.triple_eq_iff (s : P.Admissible) (t : Q.Admissible) :
    s.triple = t.triple ↔ P.Conjugate Q := by
  have eq (x : G) : P.ScalarMatch Q x ↔ s.triple = t.triple := by
    have u := (Q.scalar_iff_pairing Q t.abelian x).mp (t.invariant x).scalar
    rw [P.scalar_iff_pairing Q s.abelian,← u.1,← u.2]
    exact ⟨fun w => DoubleTriple.ext w.1 w.1 w.2,
      fun w => ⟨congrArg DoubleTriple.H w,congrArg DoubleTriple.B w⟩⟩
  rw [← equivalent_iff,equivalent_iff_scalar]
  exact ⟨fun w => ⟨1,(eq 1).mpr w⟩,fun ⟨x,w⟩ => (eq x).mp w⟩

theorem exists_admissible (h : IsAssociatorCocycle ω) {R : DoubleTriple ω}
    (e : R.Alternating) : ∃ (P : SubgroupDatum h) (s : P.Admissible), s.triple = R := by
  have kh : R.K = R.H := congrArg DoubleTriple.H e.1
  have ab : IsMulCommutative R.K := by
    rw [isMulCommutative_iff]
    intro a b
    exact Subtype.ext (R.commute a.property (kh ▸ b.property))
  obtain ⟨ψ,hψ,hb⟩ := exists_cochain_of_alternating (H := R.K) h (fun a b => R.B a b)
    (fun a => e.2 a a.property)
    (fun a b c => R.rows.mul a.property (kh ▸ b.property) (kh ▸ c.property))
    (fun a b c => R.columns.mul (kh ▸ a.property) b.property c.property)
  let P : SubgroupDatum h := ⟨R.K,ψ,hψ⟩
  have pair : P.pairing = R.B := by
    funext a b
    by_cases d : a ∈ R.K ∧ b ∈ R.K
    · rw [pairing_mem _ d.1 d.2]
      exact hb ⟨a,d.1⟩ ⟨b,d.2⟩
    · rw [pairing,dite_eq_right d,R.outside (by rwa [← kh])]
  have fam : IsInvariantProjectiveFamily ω P.H P.H P.pairing := by
    rw [pair]
    exact (show IsInvariantProjectiveFamily ω R.K R.K R.B by
      simpa only [← kh] using R.rows)
  have s : P.Admissible :=
    ⟨ab,R.normalK,fun x => (P.matches_iff_scalar P x).mpr
      ((P.pairing_invariant_iff ab R.normalK).mp fam x)⟩
  exact ⟨P,s,DoubleTriple.ext rfl kh pair⟩

end CatLib.TwistedGradedVec.SubgroupDatum
