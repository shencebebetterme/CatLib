module

public import CatLib.FusionCategory.Frobenius.ActiveIntervals
public import CatLib.FusionCategory.Frobenius.AlgebraicCharacter
public import CatLib.FusionCategory.Frobenius.FiniteCharacterTest
public import CatLib.FusionCategory.Frobenius.NonscalarIntervals
public import CatLib.FusionCategory.Frobenius.PrimeOrbit
public import CatLib.FusionCategory.Frobenius.RigidFour
public import CatLib.FusionCategory.Frobenius.RigidTriple
public import CatLib.FusionCategory.Frobenius.TraceDenominators
public import Mathlib.GroupTheory.Schreier

/-! # Local bounds at the finitely many possible denominator primes -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open ArtinBraid ColoredBraid Sphere Constituent Module
open scoped Classical

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem stabilizer_fg (w : Fin n → I) : Group.FG (stabilizer w) := by
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  have : (stabilizer w).FiniteIndex := Subgroup.finiteIndex_of_le (pure_le_stabilizer w)
  infer_instance

theorem configuration_trace_field (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    Nonempty (TraceField ρ) := by
  have := stabilizer_fg w
  exact traceField_nonempty ρ (algebraic_character ρ q rig)

/-- Only the indicated finite set of interval words needs a spectral test. -/
def testWords : Set (List (stabilizer w)) :=
  {l | 3 ≤ l.length ∧ l.length ≤ (finrank ℂ V)^2 ∧ ConnectedSupport l ∧
    (∀ g ∈ l, g ∈ intervalGenerators w) ∧ NeedsTrace ρ l ∧
    (finrank ℂ V ≤ 3 → ¬ IntervalReflections ρ) ∧
    (finrank ℂ V ≤ 5 ∨ (finrank ℂ V).Prime → (OrderedCover.ordered ρ).IsIrreducible) ∧
    (n = 4 → finrank ℂ V ≠ 3) ∧ (5 ≤ n → finrank ℂ V = 3 → ScalarObstruction ρ) ∧
    (5 ≤ n → finrank ℂ V = 3 → Motion.Inactive ρ) ∧ ¬ FiniteLineOrbit ρ}

omit [FiniteDimensional ℂ V] in
theorem testWords_finite : (testWords ρ).Finite := by
  have h := intervalGenerators_finite w
  apply (WordBound.bounded_words h.toFinset ((finrank ℂ V)^2+1)).subset
  exact fun l hl => ⟨fun g hg => h.mem_toFinset.mpr (hl.2.2.2.1 g hg),
    Nat.lt_succ_of_le hl.2.1⟩

def ShortIntervalSpectrum : Prop :=
  ∀ l ∈ testWords ρ, ∀ μ, End.HasEigenvalue (ρ l.prod) μ → IsIntegral ℤ μ

theorem integralModel_iff_short (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ ↔ ShortIntervalSpectrum ρ := by
  refine ⟨fun h l _ μ he => isIntegral_eigenvalue_of_integral_traces (ρ l.prod)
    (fun m _ => by rw [← map_pow]; exact h.stableSpan.character _) he,?_⟩
  intro h
  by_cases line : FiniteLineOrbit ρ
  · let := stabilizer_fg w
    exact integralModel_of_finite_line ρ irr q rig line
  by_cases residual : finrank ℂ V ≤ 3 → ¬ IntervalReflections ρ
  case neg =>
    push Not at residual
    exact integralModel_rank_three_reflections ρ irr q residual.2 residual.1
  by_cases pure : finrank ℂ V ≤ 5 ∨ (finrank ℂ V).Prime → (OrderedCover.ordered ρ).IsIrreducible
  case neg =>
    push Not at pure
    exact integralModel_of_reducible ρ irr q pure.2 pure.1
  by_cases four : n = 4 → finrank ℂ V ≠ 3
  case neg =>
    push Not at four
    obtain ⟨rfl,dim⟩ := four
    exact integralModel_four_rank_three ρ irr q rig dim
  have obstruction (hn : 5 ≤ n) (hd : finrank ℂ V = 3) : ScalarObstruction ρ := by
    by_contra ns
    exact residual hd.le (reflections_of_nonscalar ρ (pure (.inl (by omega))) q hd (by omega) ns)
  have inactive (hn : 5 ≤ n) (hd : finrank ℂ V = 3) : Motion.Inactive ρ := by
    by_contra active
    exact residual hd.le (reflections_of_active ρ (pure (.inl (by omega))) q hd (by omega) line active)
  obtain ⟨F⟩ := configuration_trace_field ρ irr q rig
  rw [integralModel_iff_interval_traces ρ irr q]
  intro w' _ _ hw'
  refine WordBound.trace_of_short_connected ρ F _ ?_ w' hw'
  intro l gen con len μ he
  by_cases long : 3 ≤ l.length
  · by_cases active : ∀ x ∈ l, ∃ y ∈ l, ¬ Commute x y
    · by_cases pair : ∃ x ∈ intervalGenerators w, ∃ y ∈ intervalGenerators w,
          (∀ g ∈ l, g = x ∨ g = y) ∧ Periodic ρ x ∧ RankOneUpdate.ScalarPlusRankOne (ρ y)
      · obtain ⟨x,hx,y,hy,cover,p,r⟩ := pair
        have prod := quasi_product q (intervalGenerators_pair w hx hy)
        apply isIntegral_eigenvalue_of_integral_traces _ _ he
        intro m _
        obtain ⟨u,hu,e⟩ := WordBound.repeat_word l m
        rw [← map_pow,← e]
        exact RankOneUpdate.trace_pair ρ p r prod u (fun g hg => cover g (hu g hg))
      exact h l ⟨long,len,con,gen,⟨active,pair⟩,residual,pure,four,obstruction,inactive,line⟩ _ he
    push Not at active
    obtain ⟨x,hx,hc⟩ := active
    rw [constant_word con hx hc,map_pow] at he
    apply isIntegral_eigenvalue_of_integral_traces _ _ he
    intro m _
    rw [← pow_mul]
    exact trace_pow_isIntegral_of_integral_eigenvalues _
      (fun _ => (q x (intervalGenerators_twist w (gen x hx))).integral) _
  rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · apply isIntegral_eigenvalue_of_integral_traces _ _ he
    intro m _
    simp only [List.prod_nil,map_one,one_pow,LinearMap.trace_one]
    exact isIntegral_natCast _
  · rw [List.prod_singleton] at he
    exact (q x (intervalGenerators_twist w (gen x (by simp)))).integral he
  · rw [List.prod_cons,List.prod_singleton] at he
    exact (quasi_product q (intervalGenerators_pair w (gen x (by simp)) (gen y (by simp)))).integral he
  exact False.elim (long (by simp))

/-- For each remaining word and prime, one multiplier clears the
denominators of the traces of every power of that word. -/
def LocalTraceBounds : Prop :=
  ∀ F : TraceField ρ, ∀ l ∈ testWords ρ, ∀ v ∈ F.primes, F.BoundedAt l.prod v

theorem integralModel_iff_local (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ ↔ LocalTraceBounds ρ := by
  refine ⟨fun h F l _ v _ => F.bounded_of_integral
    (fun _ => StableSpan.character h.stableSpan _) v,?_⟩
  intro h
  obtain ⟨F⟩ := configuration_trace_field ρ irr q rig
  rw [integralModel_iff_short ρ irr q rig]
  intro l hl μ he
  apply isIntegral_eigenvalue_of_integral_traces _ _ he
  intro m _
  rw [← map_pow]
  apply F.integral_of_bounded
  intro v hv
  obtain ⟨a,ha,bound⟩ := h F l hl v hv
  exact ⟨a,ha,fun t => by rw [← pow_mul]; exact bound _⟩

/-- The quasi-unipotent version suffices for the original external input. -/
def QuasiLocalBounds : Prop :=
  ∀ {J : Type 1} {m : ℕ}, 4 ≤ m → ∀ u : Fin m → J,
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (stabilizer u) W), 3 ≤ finrank ℂ W → (m = 4 → 4 ≤ finrank ℂ W) → σ.IsIrreducible →
    (Set.range fun g => LinearMap.det (σ g)).Finite →
    (∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) →
    Parabolic (twists (stabilizer u)) (Rep.of (σ.linHom σ)) → LocalTraceBounds σ

theorem esnaultGroechenig_of_local (h : QuasiLocalBounds) : EsnaultGroechenig := by
  apply esnaultGroechenig_iff_four.mpr
  intro J m hm u
  refine ⟨twistData u,cyclicTwists_peripheral u,?_⟩
  intro W _ _ _ σ d irr det localQuasi van
  have q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g := by
    intro g hg
    obtain ⟨L,hL,a⟩ := (cyclicTwists_peripheral u).transverse g hg
    exact localQuasi L hL g a
  have rig := (parabolic_iff_traceZero σ).mpr ((twistData_iff u _).mp van)
  by_cases four : m = 4 → 4 ≤ finrank ℂ W
  · exact (integralModel_iff_local σ irr q rig).mpr (h hm u σ d four irr det q rig)
  obtain rfl : m = 4 := by omega
  exact integralModel_four_rank_three σ irr q rig (by omega)

end CatLib.Frobenius.External

namespace CatLib.Frobenius.Sphere
open External ColoredBraid Module

/-- For divisibility only the periodic case of the local bounds is needed. -/
def PeriodicLocalBounds : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ finrank ℂ V → (n = 4 → 4 ≤ finrank ℂ V) → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → LocalTraceBounds ρ

theorem configuration_iff_local :
    ConfigurationIntegrality ↔ PeriodicLocalBounds := by
  constructor
  · intro h I n _ w V _ _ _ ρ _ _ irr det p rig
    exact (integralModel_iff_local ρ irr (fun g hg => (p g hg).quasiUnipotent) rig).mp
      (integralModel_of_stableSpan irr (h w ρ irr det p rig))
  intro h
  apply configuration_iff_beyond_triple.mpr
  intro I n hn w V _ _ _ ρ d irr det p rig
  have q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g :=
    fun g hg => (p g hg).quasiUnipotent
  apply (interval_traces_iff_reduced ρ q).mp
  apply (integralModel_iff_interval_traces ρ irr q).mp
  by_cases four : n = 4 → 4 ≤ finrank ℂ V
  · exact (integralModel_iff_local ρ irr q rig).mpr (h hn w ρ d four irr det p rig)
  obtain rfl : n = 4 := by omega
  exact integralModel_four_rank_three ρ irr q rig (by omega)

end CatLib.Frobenius.Sphere
