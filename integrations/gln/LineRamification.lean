/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:33:36 +08:00
-/
import integrations.gln.ConstantLine
import integrations.gln.DivisorFrobenius
import AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.PlaceBelow

/-! # From bounded arithmetic inertia to a geometric marked cover -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HE FunctionFieldLFunctionRoots₂
variable {F K B : Type} [Field F] [Field K]
    [Algebra (RatFunc K) (Cl (RatFunc F))] {b : B → K}
    {p r n : ℕ} {N : OpenNormalSubgroup (GK (RatFunc F))}
local notation "Ω₀" => Cl (RatFunc F)

/-- The centers include all the finite exceptions. At infinity only
the bound on inertia is required. -/
structure Ramified (N : OpenNormalSubgroup (GK (RatFunc F))) (b : B → K) (r : ℕ) : Prop where
  orders : ∀ W : ValuationSubring (Cl (RatFunc F)), W ≠ ⊤ →
    ∀ g, InertAt g W → g^r ∈ N
  outside : ∀ W : ValuationSubring (Cl (RatFunc F)), W ≠ ⊤ →
    coord F (Cl (RatFunc F)) ∈ W →
    (∀ i, ¬ W.valuation (coord F _ - coeff K _ (b i)) < 1) →
    ∀ g, InertAt g W → g ∈ N

theorem Ramified.wild [CharP F p] [Fact p.Prime] (A : Ramified N b r)
    (away : ¬p ∣ r) {W : ValuationSubring Ω₀} (ne : W ≠ ⊤) {g : GK (RatFunc F)}
    (h : IsWildInertia g W) : g ∈ N := by
  have prim := Valuations.primary_of_wild p h
  obtain ⟨d,m⟩ := (prim.eventually_mem (N.isOpen.mem_nhds N.one_mem)).exists
  have e : quotient N g ^ (p^d) = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr m
  have l : quotient N g ^ r = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (A.orders W ne g h.1)
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr away).pow_left d)
    (orderOf_dvd_of_pow_eq_one e) (orderOf_dvd_of_pow_eq_one l)))

variable [Algebra F K] [IsAlgClosed K] [CharP K p] [CharP F p] [Fact p.Prime]
    [Algebra (RatFunc F) (RatFunc K)] [IsScalarTower (RatFunc F) (RatFunc K) (Cl (RatFunc F))]
    [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]
    [FiniteDimensional (RatFunc K) (extension K N)] [Algebra.IsSeparable (RatFunc K) (extension K N)]

theorem ramification (H : Compatible F K) (A : Ramified N b r) (away : ¬p ∣ r)
    (w : HPlace K (extension K N)) :
    ¬p ∣ ramIndex w ∧ (tag b w = none → ramIndex w = 1) := by
  have : Algebra.IsAlgebraic (RatFunc K) Ω₀ :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc F) _
  have : IsScalarTower (RatFunc K) (extension K N) Ω₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨W,e⟩ := exists_valuationSubring_comap_algebraMap_eq₃ (Ω := Ω₀) w.val
  have nz : W ≠ ⊤ := fun a => w.property.2 <| by rw [← e,a]; ext; simp
  obtain ⟨l,m,_,o,t⟩ := ramificationFromInertia_and_conjugacy.1 p Fact.out K
    (extension K N) Ω₀ W w (line (loc w)) e (lies w)
  have k := place_ramificationIndex_unique (ram w).2.2 m (unif RatFuncLinearPrimes.isFunField _)
    (unif (curve K _) w)
  rw [k]
  constructor
  · apply t
    intro σ h u y x
    have i : IsWildInertia (σ.restrictScalars (RatFunc F)) W := ⟨⟨h,u⟩,y⟩
    exact fixes_field N σ (A.wild away nz i) x.val x.property
  intro hw
  apply o
  intro σ h u x
  apply fixes_field N σ _ x.val x.property
  apply A.outside W nz _ _ (σ.restrictScalars (RatFunc F)) ⟨h,u⟩
  · rw [← H.fix]
    have q := (coord_regular w).mp (at_ordinary hw)
    rwa [← e,ValuationSubring.mem_comap] at q
  intro i d
  apply (no_tag _).mp hw (some i)
  apply (has_value _ _).mpr
  rw [← e,valuation_comap_algebraMap_lt_one_iff₂]
  change W.valuation (coord K Ω₀ - (algebraMap K (extension K N) (b i)).val) < 1
  rw [H.fix,coe_constant]
  exact d

theorem bounds (H : Compatible F K) (A : Ramified N b r) (away : ¬p ∣ r)
    (small : Nat.card (GK (RatFunc F) ⧸ N.toSubgroup) ≤ n) : Bounds K (extension K N) p n b :=
  ⟨(field_properties (RatFunc K) N).2.2.trans small,
    fun w => (ramification H A away w).1,fun w => (ramification H A away w).2⟩

end CatLib.Frobenius.Gln.TameLine
