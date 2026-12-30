/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:02:46 +08:00
-/
import integrations.gln.CoverAgreement
import CatLib.FusionCategory.Frobenius.TorsionCover

/-! # Companions at ramified Frobenius elements

If the source has finite inertia, open compatibility determines the
characteristic polynomial and purity at every Frobenius lift, even
over the punctures. This compares the action on the entire space.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory FunctionFieldLFunctionRoots
open CommonElement ClosureIdentification
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k K k' K' : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  {p t ℓ : ℕ} [Fact p.Prime] [Fact t.Prime] [Fact ℓ.Prime] [CharP k t] [CharP k' t]
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ τ : Representation ℂ (GK K) V}
  {v z : P k K} {x y : GK K}

theorem ramified_frobenius (lc : LC) (k0 : K0) (global : B.IsFunField k K)
    (hp : (p : k) ≠ 0) (hl : (ℓ : k) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    {S : Set (P k K)} (few : S.Finite)
    (agree : ∀ v ∉ S, ∀ x ∈ (places k K).frobenius v, (ρ x).charpoly = (τ x).charpoly)
    (pure : ∀ v ∉ S, ∀ x ∈ (places k K).frobenius v, PureAt ρ x)
    {r : ℕ} (pos : 0 < r) (kill : ∀ v : P k K, ∀ g ∈ (places k K).inertia v, ρ (g^r) = 1)
    (fr : x ∈ (places k K).frobenius v) :
    (ρ x).charpoly = (τ x).charpoly ∧ PureAt ρ x := by
  obtain ⟨q,hq⟩ := CharP.exists k
  have : Fact q.Prime := ⟨CharP.char_is_prime k q⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨N,_,det⟩ := PlaceContinuous.torsion_cover (κ := κ) c pos
  let π := QuotientGroup.mk' N.toSubgroup
  have a : IsOpen (π.ker : Set (GK K)) := by unfold π; rw [QuotientGroup.ker_mk']; exact N.isOpen
  obtain ⟨s,e,g,hg,rfl⟩ := fr
  obtain ⟨H,o,m,z⟩ := frobenius_cover global e hg a
  obtain ⟨l,L,fl,fin,fL,alg,ch,b,⟨T⟩⟩ := field_of_cover global hp o
  have un (u : P l L) (j : GK L) (hj : j ∈ (places l L).inertia u) :
      ρ (restriction T j) = 1 := by
    obtain ⟨w,hw,f⟩ := hj
    obtain ⟨w,n,h⟩ := cover_inertia T (not_top hw) f
    obtain ⟨v,hv⟩ := place_exists (k := k) n
    exact det _ ((QuotientGroup.eq_one_iff _).mp (z _ (T.i j).property _ n h))
      (kill v _ ⟨w,hv,h⟩)
  obtain ⟨y,hy⟩ := T.ex (H.inv_mem m)
  change restriction T y = g⁻¹ at hy
  have ht : (p : l) ≠ 0 := fun bad =>
    hp ((CharP.cast_eq_zero_iff k q p).mpr ((CharP.cast_eq_zero_iff l q p).mp bad))
  have hu : (ℓ : l) ≠ 0 := fun bad =>
    hl ((CharP.cast_eq_zero_iff k q ℓ).mpr ((CharP.cast_eq_zero_iff l q ℓ).mp bad))
  have r := agree_cover T lc k0 global b ht hu o c d few agree un pure
    (v := v) (g := y) ⟨s,e,g,hg,hy.symm⟩
  rwa [hy] at r

open Lean in
run_cmd do
  for name in [``ramified_frobenius] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
