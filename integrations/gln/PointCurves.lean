/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:48:48 +08:00
-/
import integrations.gln.CurveWeights
import CatLib.FusionCategory.Frobenius.CompactCoefficients
import CatLib.FusionCategory.Frobenius.PointSpectra

/-! # Point tests on a punctured curve, with degrees over the constant field -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency false

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} {D : Set (A × ℕ)}

theorem compact_coefficients [CompactSpace A] [T2Space A] [IsTopologicalGroup A]
    (c : PlaceContinuous κ.toRingHom ρ) : FiniteCoefficients κ ρ :=
  finite_coefficients_compact (f := (Units.coeHom _).comp (adicMatrices κ ρ))
    (adicMatrices.cont (κ := κ) c)

namespace AffineCurve

variable (C : AffineCurve i p)

/-- The tests record the degree and arithmetic Frobenius at every good place. -/
def Points (D : Set (A × ℕ)) : Prop :=
  ∀ v : P C.k C.K, v ∉ C.cut → ∀ s : ClosureValuationSubring C.K, below s = v.val →
    ∀ g, FrobAt g s → (C.map g,v.deg) ∈ D

variable {C}

omit [Fact p.Prime] in
theorem Points.mem (h : C.Points D) {s : ClosureValuationSubring C.K}
    (hs : IsPlaceOff C.Z s) {g} (hg : FrobAt g s) : ∃ d, (C.map g,d) ∈ D := by
  obtain ⟨v,e⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := C.k) hs.1
  refine ⟨v.deg,h v ?_ s e.symm g hg⟩
  rw [C.mem_cut,e]
  exact hs.2

omit [Fact p.Prime] in
theorem Points.pure (h : C.Points D) (a : PureOver D ρ) : C.Pure ρ := by
  intro s hs g hg
  obtain ⟨d,u⟩ := h.mem hs hg
  exact a _ d u

omit [Fact p.Prime] in
theorem Points.matching (h : C.Points D) (a : MatchingAt D ρ τ) : C.Matches ρ τ := by
  intro s hs g hg n _
  obtain ⟨_,u⟩ := h.mem hs hg
  exact a.powers u n

theorem Points.bound (h : C.Points D) (hp : ℓ ≠ p)
    {R : ℝ} (a : BoundedOver D ρ R) : C.Bounded ρ R := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨v,hv⟩ := C.good_place
  obtain ⟨s,hs,hg⟩ := CongruenceComparison.fx hB v
  exact ⟨v,hv,s,hs,_,hg,a _ _ (h v hv s hs _ hg)⟩

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace A] (N : NormalInclusion i)

include C N in
theorem finite_cycles (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) :
    FiniteDimensional ℂ (adicCocycles κ.toRingHom (pull ρ i)) := by
  have := (cocycleTrace_holds ℓ p C.k C.K
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩ ⊤ C.Z _ (C.dualMatrix κ ρ)
    isOpen_univ C.few C.puncture (C.adic c (compact_coefficients c))).1
  exact Module.Finite.of_injective (C.liftMap κ ρ N) (C.lift_injective κ ρ N)

variable [CompactSpace M] [T2Space M] (F : C.Constants)

theorem compares_first (hp : ℓ ≠ p) (ht : t ≠ p) (tests : C.Points D) (R : ℝ) :
    N.ComparesFirst κ.toRingHom ι.toRingHom D (C.map F.lift) R := by
  intro V W _ _ _ _ _ _ ρ τ c d _ _ a b h
  have e := compact_coefficients (κ := κ) c
  have f := compact_coefficients (κ := ι) d
  have := C.finite_first N hp c e
  have := C.finite_first N ht d f
  refine ⟨inferInstance,inferInstance,?_⟩
  have z := (F.spectra N hp ht c e d f (tests.pure a) (tests.pure b) (tests.matching h)).2
  exact congrArg (fun P : Polynomial ℂ => P.roots.filter (fun z => R ≤ ‖z‖)) z

theorem compares_invariants (hp : ℓ ≠ p) (ht : t ≠ p) (tests : C.Points D)
    {R : ℝ} (hr : 0 < R) :
    N.ComparesInvariants κ.toRingHom ι.toRingHom D (C.map F.lift) R := by
  intro V W _ _ _ _ _ _ ρ τ c d a b h
  exact F.leading N hp ht c (compact_coefficients (κ := κ) c)
    d (compact_coefficients (κ := ι) d)
    hr (tests.bound hp a) (tests.bound ht b) (tests.matching h)

end AffineCurve

end CatLib.Frobenius.Gln
