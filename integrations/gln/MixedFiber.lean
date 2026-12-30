/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:19:34 +08:00
-/
import integrations.gln.MixedBounds
import integrations.gln.FiberWeights

/-! # Separating the leading invariant eigenvalues for mixed coefficients

One good place bounds the moduli on the invariant subrepresentation
and on every simple constituent of the quotient. After the trace
calculation this gives a strict gap between first cohomology and the
part of the invariant spectrum at the given radius.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues Module

namespace AffineCurve

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} {C : AffineCurve i p} {R : ℝ}

/-- A bound at one good place. The element is arithmetic Frobenius. -/
def Bounded (C : AffineCurve i p) (ρ : Representation ℂ A V) (R : ℝ) : Prop :=
  ∃ v : P C.k C.K, v ∉ C.cut ∧ ∃ s : ClosureValuationSubring C.K, below s = v.val ∧
    ∃ g, FrobAt g s ∧ ∀ x ∈ (ρ (C.map g)).charpoly.roots, ‖x‖ ≤ R ^ v.deg

namespace Constants

variable (F : C.Constants)

theorem mixed_expansion (th : CurveTheorems) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (hr : 0 ≤ R) (bound : C.Bounded ρ R) :
    Nonempty (CurveExpansion (Nat.card C.k * R^2) (F.total (fun g => character ρ g⁻¹))) := by
  obtain ⟨v,hv,s,hs,g,hg,k⟩ := bound
  have hl : (ℓ : C.k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C.k p]
    exact fun d => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d).symm)
  have u : ∀ x ∈ C.localRoots κ ρ v, ‖κ.symm.toRingHom x‖ ≤ R ^ v.deg := by
    rw [← (C.has_roots hp c e v hv).2 s hs g hg]
    change ∀ x ∈ (C.dualMatrix κ ρ g⁻¹).charpoly.roots, _
    intro x hx
    simp only [dualMatrix,inv_inv,Matrix.charpoly_transpose,matrixPlace.charpoly,
      (IsAlgClosed.splits _).roots_map] at hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    change ‖κ.symm (κ y)‖ ≤ _
    rw [κ.symm_apply_apply]
    exact k y hy
  obtain ⟨Z,P,h,z,w⟩ := th.mixed_bounds C.global hl (C.dual c e) C.cut
    (C.localRoots κ ρ) κ.symm.toRingHom C.some_cut (C.has_roots hp c e) hr v hv u
  refine ⟨⟨Z.map κ.symm,P.map κ.symm,?_,?_,?_,fun n hn => ?_⟩⟩
  · intro m
    obtain ⟨x,hx,eq⟩ := Multiset.mem_map.mp m
    exact h.1 ((map_eq_zero_iff κ.symm κ.symm.injective).mp eq ▸ hx)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact z a ha
  · intro m
    obtain ⟨x,hx,eq⟩ := Multiset.mem_map.mp m
    exact w ((map_eq_zero_iff κ.symm κ.symm.injective).mp eq ▸ hx)
  rw [F.local_formula th.rational hp c e n hn,h.2 n hn,map_sub]
  simp only [psm,map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace M] [T2Space M]
  (N : NormalInclusion i)

omit [T2Space M] in
theorem invariant_bound (hp : ℓ ≠ p) (hr : 0 ≤ R) (bound : C.Bounded ρ R) :
    ∀ z ∈ (C.h0 N ρ F).charpoly.roots, ‖z‖ ≤ R := by
  obtain ⟨S,b⟩ := Submodule.exists_isCompl (pull ρ i).invariants
  obtain ⟨v,hv,s,hs,g,hg,k⟩ := bound
  rw [roots_of_character_sum (N.character b)] at k
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨_,eq⟩ := p0 ℓ p C.k C.K hB F.r F.size
  have m := (((eq v).2 s hs).2.2 g).mp hg
  have r : (N.coefficients ρ).h0 (C.map g) = C.h0 N ρ F ^ v.deg := by
    simpa only [Nat.div_self m.1,pow_one] using F.invariant_power ρ N (n := v.deg) m (dvd_refl _)
  rw [r] at k
  intro z hz
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt (d1 hB v)) hr
  rw [← norm_pow]
  apply k
  refine Multiset.mem_add.mpr (.inl ?_)
  have a := End.hasEigenvalue_iff_isRoot_charpoly (C.h0 N ρ F) z
  rw [Polynomial.mem_roots (C.h0 N ρ F).charpoly_monic.ne_zero,← a] at hz
  rw [Polynomial.mem_roots (C.h0 N ρ F ^ v.deg).charpoly_monic.ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  exact hz.pow v.deg

theorem mixed_bound (th : CurveTheorems) (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (hr : 0 ≤ R) (bound : C.Bounded ρ R)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))] :
    ∀ z ∈ (C.h1 N c F).charpoly.roots, Nat.card C.k * ‖z‖ ^ 2 ≤ R ^ 2 := by
  have inv := F.invariant_bound N hp hr bound
  obtain ⟨S,b⟩ := Submodule.exists_isCompl (pull ρ i).invariants
  obtain ⟨v,hv,s,hs,g,hg,k⟩ := bound
  rw [roots_of_character_sum (N.character b)] at k
  have q : FiniteCoefficients κ (N.quotient b) := e.map (Diagonal.projectEnd b.symm) (fun _ => rfl)
  have u : C.Bounded (N.quotient b) R :=
    ⟨v,hv,s,hs,g,hg,fun x hx => k _ (Multiset.mem_add.mpr (.inr hx))⟩
  exact F.h1_estimate N th hp c e b inv
    (F.mixed_expansion th hp (N.quotient_continuous b c) q hr u).some

theorem leading_comparison (th : CurveTheorems) (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι τ)
    (hr : 0 < R) (a : C.Bounded ρ R) (b : C.Bounded τ R) (h : C.Matches ρ τ) :
    (C.h0 N ρ F).charpoly.roots.filter (fun z => R ≤ ‖z‖) =
      (C.h0 N τ F).charpoly.roots.filter (fun z => R ≤ ‖z‖) := by
  have := C.finite_first N hp c e
  have := C.finite_first N ht d f
  have gt : 1 < (Nat.card C.k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := C.k))
  have lt : ∀ z : ℂ, (Nat.card C.k : ℝ) * ‖z‖ ^ 2 ≤ R^2 → ¬ R ≤ ‖z‖ := by
    intro z l le
    have k := mul_lt_mul_of_pos_right gt (pow_pos hr 2)
    rw [one_mul] at k
    exact k.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le le _)
      (Nat.cast_nonneg _)).trans l)
  have e₁ := congrArg (Multiset.filter fun z : ℂ => R ≤ ‖z‖) (C.comparison N hp ht c e d f h F)
  rw [Multiset.filter_add,Multiset.filter_add,Multiset.filter_eq_nil.mpr
    (fun z hz => lt z (F.mixed_bound N th hp c e hr.le a z hz)),
    Multiset.filter_eq_nil.mpr (fun z hz => lt z (F.mixed_bound N th ht d f hr.le b z hz)),
    add_zero,add_zero] at e₁
  exact e₁

end Constants
end AffineCurve
end CatLib.Frobenius.Gln
