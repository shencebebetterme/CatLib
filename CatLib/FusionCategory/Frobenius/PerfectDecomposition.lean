/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:49:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedDecomposition
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Geometric decomposition over imperfect rational function fields

Adapted from constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/Foundations/FundamentalGroups/LevelZeroDatum/AutomorphismGroupCompact.lean
(Apache 2.0, see LICENSES/gln). We use the perfect closure for arbitrary
algebraic closures, including the given special line. We also record
precisely what can be inferred from invariance under the geometric group. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem krull_continuous [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* Gal(E/K))
    (c : ∀ z, IsLocallyConstant fun g => f g z) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt,map_one]
  intro S m
  obtain ⟨T,fin,h⟩ := (krullTopology_mem_nhds_one_iff K E S).mp m
  obtain ⟨s,hs⟩ : T.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  rw [Filter.mem_map]
  let U : Set G := ⋂ a : (s : Set E), {g | f g a.val = a.val}
  have o : IsOpen U := isOpen_iInter_of_finite fun a => (c a.val).isOpen_fiber _
  apply Filter.mem_of_superset (o.mem_nhds (show 1 ∈ U from mem_iInter.mpr fun a => by simp))
  intro g t
  apply h
  rw [SetLike.mem_coe,← hs,IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  exact fixed_vars (g := (f g).toRingEquiv) (f g).commutes (z := fun a : (s : Set E) => a.val)
    (fun a => mem_iInter.mp t a) (show z ∈ IntermediateField.adjoin K _ from by
      rw [Subtype.range_coe_subtype]
      exact hz)

variable [IsAlgClosed E] [Algebra.IsAlgebraic K E]

theorem perfect_galois : IsGalois (perfectClosure K E) E := by
  have : Algebra.IsAlgebraic (perfectClosure K E) E := Algebra.IsAlgebraic.tower_top (K := K) _
  have : Algebra.IsSeparable (perfectClosure K E) E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal (perfectClosure K E) E := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x,IsAlgClosed.splits _⟩
  exact IsGalois.mk

theorem geometric_compact : CompactSpace Gal(E/K) := by
  let T := perfectClosure K E
  have : IsGalois T E := perfect_galois
  let f : Gal(E/T) →* Gal(E/K) := MonoidHom.mk' (fun g => g.restrictScalars K) (fun _ _ => rfl)
  have s : Surjective f := by
    intro g
    have h : g.toAlgHom.comp T.val = T.val := Subsingleton.elim _ _
    exact ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
      (fun a => DFunLike.congr_fun h a),AlgEquiv.ext fun _ => rfl⟩
  exact s.compactSpace (krull_continuous f (fun z => Affine.generic_locally_constant z))

theorem invariant_power {u : E} (h : ∀ g : Gal(E/K), g u = u) :
    ∃ m : ℕ, 0 < m ∧ u^m ∈ (algebraMap K E).range := by
  let T := perfectClosure K E
  have : IsGalois T E := perfect_galois
  let B : IntermediateField T E := ⊥
  have p : u ∈ B := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B,IntermediateField.mem_fixedField_iff]
    exact fun g _ => h (g.restrictScalars K)
  obtain ⟨v,rfl⟩ := IntermediateField.mem_bot.mp p
  obtain ⟨n,r⟩ := (mem_perfectClosure_iff (F := K)).mp v.2
  exact ⟨_,pow_pos (expChar_pos K (ringExpChar K)) n,r⟩

theorem cusp_small (a : constants k U) (b : constants k W)
    (u : U.valuation x < 1) (w : W.valuation x < 1)
    {y : N} (mem : y ∈ Base k x) (sm : U.valuation y < 1) : W.valuation y < 1 := by
  obtain ⟨c,d,n,e⟩ := (a.divisor u).fraction mem ((U.valuation_le_one_iff _).mp sm.le)
  have h := ((a.divisor u).small c).mp (by rw [← e,map_mul,(a.divisor u).unit n,mul_one]; exact sm)
  have l := ((b.divisor w).small c).mpr h
  rwa [← e,map_mul,(b.divisor w).unit n,mul_one] at l

theorem cusp_conjugate [Infinite k] [IsAlgClosed N] [Algebra.IsAlgebraic (Base k x) N]
    (a : constants k U) (b : constants k W)
    (u : U.valuation x < 1) (w : W.valuation x < 1) :
    ∃ g : Γ k x, ∀ v, g v ∈ W ↔ v ∈ U := by
  have : CompactSpace (Γ k x) := geometric_compact
  let ρ := action (Base k x)
  have c : ∀ d : k, algebraMap k N d ∈ invariants ρ := fun d g => fixes_scalar g d
  have d : localOrbit ρ := fun z => Affine.generic_locally_constant z
  apply conjugate_rings (a.available c) (b.available c) many d
  intro v t
  obtain ⟨n,pos,r,e⟩ := invariant_power (K := Base k x) (u := v) t
  have m : v^n ∈ Base k x := e ▸ r.2
  rw [← pow_lt_one_iff_of_nonneg zero_le pos.ne',← map_pow,
      ← pow_lt_one_iff_of_nonneg (a := W.valuation v) zero_le pos.ne',← map_pow]
  exact ⟨cusp_small a b u w m,cusp_small b a w u m⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
