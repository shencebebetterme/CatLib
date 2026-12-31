/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:35:58 +08:00
-/
import integrations.gln.LineFrobenius

/-! # Arithmetic lifts on a geometric cover -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HE FunctionFieldLFunctionRoots₂
variable {F K B I : Type} [Field F] [Field K] [Algebra (RatFunc K) (Cl (RatFunc F))]
    [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K] {p n r : ℕ} [Fact p.Prime] [CharP F p]
    [IsAlgClosed K] {N : OpenNormalSubgroup (GK (RatFunc F))}
    [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]
    [FiniteDimensional (RatFunc K) (extension K N)] [Algebra.IsSeparable (RatFunc K) (extension K N)]
    {W : ValuationSubring (Cl (RatFunc F))} {w : HPlace K (extension K N)}
    {φ : K ≃+* K} {g : GK (RatFunc F)}
local notation "Ω₀" => Cl (RatFunc F)
local notation "E₀" => extension K N

omit [Finite F] [Algebra.IsAlgebraic F K] [CharP F p] [Fact p.Prime] in
theorem reduction (H : Compatible F K)
    (e : W.comap (algebraMap E₀ Ω₀) = w.val)
    (fr : FrobAt g W) (m : Over g φ.toRingHom) :
    ∀ z ∈ w.val, value (curve K E₀) w ((H.aut N m).σ z) = φ (value (curve K E₀) w z) := by
  intro z hz
  have u : z.val ∈ W := by
    change z ∈ W.comap (algebraMap E₀ Ω₀)
    rwa [e]
  have h : (H.aut N m).σ z ∈ w.val := by
    rw [← e,ValuationSubring.mem_comap]
    exact (fr.1 _).mpr u
  apply (value_iff _ w h _).mpr
  have t := (value_iff (curve K E₀) w hz _).mp rfl
  rw [← e,valuation_comap_algebraMap_lt_one_iff₂] at t ⊢
  let c := value (curve K E₀) w z
  change W.valuation (z.val - (algebraMap K E₀ c).val) < 1 at t
  change W.valuation (g z.val - (algebraMap K E₀ (φ c)).val) < 1
  rw [coe_constant] at t ⊢
  rw [← show g (coeff K Ω₀ c) = coeff K Ω₀ (φ c) from m c,← map_sub]
  exact transports fr t

omit [Finite F] [Algebra.IsAlgebraic F K] [CharP F p] [Fact p.Prime] in
theorem above_center (H : Compatible F K) {a : F} (l : loc w = some (algebraMap F K a))
    (e : W.comap (algebraMap E₀ Ω₀) = w.val) :
    W.valuation (coord F Ω₀ - coeff F Ω₀ a) < 1 := by
  have h := (has_value _ _).mp l
  rw [← e,valuation_comap_algebraMap_lt_one_iff₂] at h
  change W.valuation (coord K Ω₀ - (algebraMap K E₀ (algebraMap F K a)).val) < 1 at h
  rwa [coe_constant,H.fix,H.base] at h

include p in
theorem lift_exists (H : Compatible F K) (pow : ∀ x, φ x = x ^ Nat.card F)
    (c : F) (l : loc w = some (algebraMap F K c)) :
    ∃ g : GK (RatFunc F), g⁻¹ ∈ (places F (RatFunc F)).frobenius (line (some c)) ∧
      ∃ m : Over g φ.toRingHom, ∀ z ∈ w.val,
        value (curve K E₀) w ((H.aut N m).σ z) = φ (value (curve K E₀) w z) := by
  obtain ⟨V,e⟩ := exists_valuationSubring_comap_algebraMap_eq₃ (Ω := Ω₀) w.val
  have h := above_center H l e
  have eq : HE.below V = (line (some c)).val := by
    apply centered
    unfold HE.below
    rw [valuation_comap_algebraMap_lt_one_iff₂,map_sub]
    exact h
  obtain ⟨g,fr,m⟩ := at_center (p := p) _ eq pow
  exact ⟨g,⟨V,eq,g,fr,rfl⟩,m,reduction H e fr m⟩

end CatLib.Frobenius.Gln.TameLine
