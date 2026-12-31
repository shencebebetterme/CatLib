/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:52:54 +08:00
-/
import integrations.gln.FiniteTame
import AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusRelation
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaLemmas
import CatLib.FusionCategory.Frobenius.QuasiRigid.InertiaTransfer
import AnabelianGeometry.Foundations.Valuations.Inertia.InertiaClosed

/-! # The tame relations at every puncture of a function field

The commutator calculation uses GLN’s Frobenius relation with exponent one. Both the commutator and the error for arithmetic Frobenius are pro-p elements.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

variable {l p : ℕ} [Fact l.Prime]

theorem inertial_relations (h : IsFunctionFieldCharPrimeToEll l p ka K)
    {v : P ka K} {w : ClosureValuationSubring K} (hw : below w = v.val) :
    Inertia.Relations p (InertiaGroupAt w) := by
  have hK := h.2.2.2.2
  have := Fact.mk h.1
  have : CharP ka p := h.2.2.2.1
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have nt : w ≠ ⊤ := fun e => v.2.2 (hw.symm.trans (e ▸ below_top_eq_top))
  have u {g : GK K} (z : IsWildInertia g w) : Primary p g := by
    apply (primary_iff _).mpr
    exact fun N => AffineCurveCorrespondences.WildInertiaFrobenius.wildPro p hK w nt _ z N
      (N.isOpen.mem_nhds N.one_mem)
  constructor
  · convert InertiaClosedness.isClosed_inert (K := K) w using 1
    exact Set.ext fun _ => mem_inertiaGroupAt_iff
  · intro g hg a ha
    rw [mem_inertiaGroupAt_iff] at hg ha
    have z := isWildInertia_pow_inv_mul_frobenius_conj (q := 1) hg.1 hg.2 ha.1
      (fun x hx => by rw [pow_one]; exact ha.2 x hx)
    rw [pow_one] at z
    exact u z
  let q := Nat.card (IsLocalRing.ResidueField (below w))
  have size : q = Nat.card ka ^ v.deg := by
    unfold q
    rw [hw]
    exact ((FunctionFieldLFunctionRoots.base_holds _ _ hK).2.2.2.2.2.2.1 v).2
  have b : 1 < q := by
    let := Fintype.ofFinite ka
    rw [size,Nat.card_eq_fintype_card]
    exact one_lt_pow₀ Fintype.one_lt_card (Nat.ne_of_gt (d1 h v))
  have : Finite (IsLocalRing.ResidueField (below w)) :=
    Nat.finite_of_card_ne_zero (Nat.ne_of_gt (lt_trans Nat.zero_lt_one b))
  obtain ⟨a,t,c⟩ := exists_frobenius_algClosure_pow_card w 1
  refine ⟨q,a,b,fun g hg => ?_⟩
  rw [mem_inertiaGroupAt_iff] at hg
  exact u (isWildInertia_pow_inv_mul_frobenius_conj hg.1 hg.2 t
    (fun x hx => by simpa only [pow_one] using c x hx))

open Lean in
run_cmd do
  for name in [``inertial_relations] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
