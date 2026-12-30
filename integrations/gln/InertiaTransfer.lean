/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:18:20 +08:00
-/
import integrations.gln.InertiaRanks
import CatLib.FusionCategory.Frobenius.TorsionCover

/-! # Companions preserve bounded inertia

Apply the regular representation of an auxiliary finite quotient that
detects torsion of the specified order. This supplies the local conclusion
even at the omitted places, without assuming any compatibility of the
two systems there. The last step checks the wild-inertia condition in
the Euler characteristic formula.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open External.Companion Module FrobeniusOnCocyclesPart06

variable {ka K V F : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l m : ℕ} [Fact l.Prime] [Fact m.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group F] [Finite F]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ι : ℂ ≃+* PadicAlgCl m}
  {ρ τ : Representation ℂ (GK K) V} {f : GK K →* F}

omit [Finite ka] in
theorem inertia_pow {v : P ka K} {g : GK K} (h : g ∈ (places ka K).inertia v) (r : ℕ) :
    g^r ∈ (places ka K).inertia v := by
  obtain ⟨s,hs,hg⟩ := h
  exact ⟨s,hs,mem_inertiaGroupAt_iff.mp
    (Subgroup.pow_mem (InertiaGroupAt s) (mem_inertiaGroupAt_iff.mpr hg) r)⟩

/-- Comparison on the open curve suffices to check relations inside
each inertia group, provided the source has a bound on its inertia. -/
theorem LocalFactors.inertia (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    {r : ℕ} (hr : 0 < r) (kill : ∀ v ∈ S, ∀ g ∈ (places ka K).inertia v, ρ (g^r) = 1) :
    ∀ v : P ka K, ∀ g ∈ (places ka K).inertia v, ρ g = 1 → τ g = 1 := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨N,sub,det⟩ := PlaceContinuous.torsion_cover (κ := κ) c hr
  let f := QuotientGroup.mk' N.toSubgroup
  have ko : IsOpen (f.ker : Set (GK K)) := by unfold f; rw [QuotientGroup.ker_mk']; exact N.isOpen
  have k (g) : f g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff _
  intro v g hg h
  by_cases hv : v ∈ S
  · apply facts.preserve hK hl hm ⟨v,hv⟩ c d a b eq ko _ _ v hv g hg ((k _).mpr (sub _ h))
    · exact fun w hw x hx => (k _).mpr (sub _ (a.outside w hw x hx))
    exact fun w hw x hx he => det _ ((k _).mp he) (kill w hw x hx)
  exact b.outside v hv g hg

variable {H J : Type} [Group H] [Group J] {u : GK K →* H} {d : ℕ}

/-- A common order prime to the characteristic at the finitely many
punctures. The map can be ramified at all the punctures. -/
structure FiniteTame (S : Finset (P ka K)) (u : GK K →* H) : Prop where
  outside : ∀ v ∉ S, (places ka K).Unramified u v
  orders : ∃ r : ℕ, 0 < r ∧ (r : ka) ≠ 0 ∧
    ∀ v ∈ S, ∀ g ∈ (places ka K).inertia v, u (g^r) = 1

omit [Finite ka] in
theorem FiniteTame.unramified (S : Finset (P ka K)) (h : ∀ v, (places ka K).Unramified u v) :
    FiniteTame S u := by
  refine ⟨fun v _ => h v,1,one_pos,by simp,?_⟩
  exact fun v _ g hg => by rw [pow_one]; exact h v g hg

omit [Finite ka] in
theorem FiniteTame.of_inertia (h : FiniteTame S u) {w : GK K →* J}
    (k : ∀ v : P ka K, ∀ g ∈ (places ka K).inertia v, u g = 1 → w g = 1) :
    FiniteTame S w := by
  obtain ⟨r,hr,o,kill⟩ := h.orders
  exact ⟨fun v hv g hg => k _ _ hg (h.outside v hv g hg),
    r,hr,o,fun v hv g hg => k v _ (inertia_pow hg r) (kill v hv g hg)⟩

omit [Finite ka] in
theorem FiniteTame.unr {σ : Gal K l d} (h : FiniteTame S σ.ρ) (v) (hv : v ∉ S) :
    σ.Unr v := fun s hs g hg => h.outside v hv g ⟨s,hs,hg⟩

omit [Finite ka] in
theorem FiniteTame.wild {σ : Gal K l d} (h : FiniteTame S σ.ρ)
    {p : ℕ} (hB : IsFunctionFieldCharPrimeToEll l p ka K) :
    ∀ g ∈ WildInertiaOver p (B2.sS S), σ.ρ g = 1 := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CharP ka p := hB.2.2.2.1
  obtain ⟨r,hr,o,kill⟩ := h.orders
  have cop := hB.1.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff ka p r).mpr o)
  rintro g ⟨⟨s,_,⟨v,hv,hs⟩,hg⟩,a⟩
  apply Units.ext
  refine prime_power_trivial ((Units.coeHom _).comp σ.ρ) σ.cont a hr cop ?_
  exact (map_pow ((Units.coeHom _).comp σ.ρ) g r).symm.trans
    (congrArg Units.val (kill v hv g ⟨s,hs.symm,hg⟩))

end CatLib.Frobenius.Gln
