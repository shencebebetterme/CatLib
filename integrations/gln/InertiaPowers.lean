/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:09:19 +08:00
-/
import integrations.gln.CoverWeights
import AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusRelation
import AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaLemmas

/-! # The Frobenius relation at one geometric puncture

Frobenius fixes the chosen lift of the puncture. Its wild error remains primary inside the open cover.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open HE HR LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
open Module adicCocycles
variable {ℓ p : ℕ} [Fact ℓ.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
local notation "Γ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
local notation "Δ" => GeometricGaloisSubgroup₇ p H

variable {w : ClosureValuationSubring K} {a : GK K}

theorem orbit_stable {J : Subgroup (GK K)} (L : NormalInclusion J.subtype)
    (aw : act a w = w) {v : ClosureValuationSubring K} (ne : mk J v ≠ mk J w) :
    mk J (act a v) ≠ mk J w := by
  intro e
  obtain ⟨g,hg,he⟩ := (eqv J).trans ((mk_eq _).mp e) ((mk_eq' _).mp rfl)
  apply ne
  refine Quot.sound ⟨(L.action a⁻¹ ⟨g,hg⟩).val,(L.action a⁻¹ ⟨g,hg⟩).property,?_⟩
  change act (J.subtype (L.action a⁻¹ ⟨g,hg⟩)) v = w
  rw [L.conjugate,inv_inv,act_mul,act_mul,Subgroup.subtype_apply,he]
  simpa only [aw] using act_inv a w

theorem other_stable (h : IsFunctionFieldCharPrimeToEll ℓ p k K)
    (L : NormalInclusion (Δ).subtype) (aw : FrobAt a w) (n : ℕ) :
    ∀ g ∈ otherInertia Δ w, L.action (a^n) g ∈ otherInertia Δ w := by
  have eq : act (a^n) w = w := by
    induction n with
    | zero => rw [pow_zero,act_one]
    | succ n ih => rw [pow_succ',act_mul,ih,act_iff.mpr aw.1]
  rintro g ⟨v,nt,ne,m⟩
  refine ⟨_,act_ne _ nt,orbit_stable L eq ne,?_⟩
  change InertAt ((Δ).subtype (L.action _ _)) _
  rw [L.conjugate]
  exact conjugate_inertia h nt m _

theorem primary_error_at {q : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    (hK : B.IsFunField k K) (L : NormalInclusion (Δ).subtype) (nt : w ≠ ⊤)
    (aw : FrobAt a w) (card : Nat.card (IsLocalRing.ResidueField (below w)) = q)
    {t : Δ} (it : InertAt t.val w) :
    Primary p ((t ^ q)⁻¹ * L.action a t) := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have m := isWildInertia_pow_inv_mul_frobenius_conj it.1 it.2 aw.1 aw.2
  rw [card] at m
  apply Primary.subgroup
  change Primary p ((Δ).subtype ((t ^ q)⁻¹ * L.action a t))
  rw [map_mul,map_inv,map_pow,L.conjugate]
  apply (primary_iff _).mpr
  exact fun N => AffineCurveCorrespondences.WildInertiaFrobenius.wildPro p hK w nt _ m N
    (N.isOpen.mem_nhds N.one_mem)

theorem primary_error [Fact p.Prime] [Finite k] [CharP k p]
    (hK : B.IsFunField k K) (L : NormalInclusion (Δ).subtype) (nt : w ≠ ⊤)
    (aw : FrobAt a w) (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k)
    {t : Δ} (it : InertAt t.val w) :
    Primary p ((t ^ Nat.card k)⁻¹ * L.action a t) := by
  exact primary_error_at hK L nt aw card it

open Lean in
run_cmd do
  for name in [``other_stable, ``primary_error_at, ``primary_error] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
