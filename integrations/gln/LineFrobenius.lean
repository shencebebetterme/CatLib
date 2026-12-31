/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:35:03 +08:00
-/
import integrations.gln.LineRamification
import integrations.gln.CurveSpecialization

/-! # Lifting Frobenius from a rational point of the line -/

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
open RatFuncValuations RatFuncLinearPrimes External.Companion.Affine.NormalExtension

theorem centered [Finite F] (V : ValuationSubring (RatFunc F)) (a : F)
    (h : V.valuation (RatFunc.X - RatFunc.C a) < 1) : V = (line (some a)).val := by
  have nt : V ≠ ⊤ := by
    intro e
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄,e] at h
    exact h.elim (lin_ne_zero _) (fun z => z (ValuationSubring.mem_top _))
  let w : HPlace F (RatFunc F) := ⟨V,valuation_mem (algebraMap F (RatFunc F)) V,nt⟩
  obtain ⟨u,e⟩ := pl_surjective₃ w
  have z : V = (pl u).val := congrArg Subtype.val e
  rw [z,(pl_valuation_isEquiv_wv u).lt_one_iff_lt_one] at h
  cases u with
  | none =>
    rw [wv_none_X_sub_C] at h
    simp at h
  | some u =>
    have v := (wv_some_X_sub_C_ne_one_iff u a).mp h.ne
    subst u
    exact z

theorem finite_constant [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Fact p.Prime] [CharP F p] (a : K) : coeff K Ω₀ a ∈ kSet (K := RatFunc F) p := by
  let L := IntermediateField.adjoin F ({a} : Set K)
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral a)
  have : Finite L := Module.finite_of_finite F
  let := Fintype.ofFinite L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨d,_,e⟩ := FiniteField.card L p
  let z : L := ⟨a,IntermediateField.mem_adjoin_simple_self F a⟩
  let i := ((algebraMap (RatFunc K) Ω₀).comp RatFunc.C).comp L.val.toRingHom
  refine ⟨d,d.pos,?_⟩
  change i z ^ _ = i z
  rw [← e,← map_pow,FiniteField.pow_card]

omit [Algebra (RatFunc K) (Cl (RatFunc F))] in
theorem transports {g : GK (RatFunc F)} {W : ValuationSubring (Cl (RatFunc F))}
    (fr : FrobAt g W) {z : Ω₀} (m : W.valuation z < 1) : W.valuation (g z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₄] at m ⊢
  rw [map_eq_zero,← map_inv₀,fr.1]
  exact m

variable [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K] [Fact p.Prime] [CharP F p]
    {φ : K ≃+* K} {W : ValuationSubring (Cl (RatFunc F))}

include p in
theorem at_center (a : F) (l : HE.below W = (line (some a)).val)
    (pow : ∀ x, φ x = x ^ Nat.card F) :
    ∃ g : GK (RatFunc F), FrobAt g W ∧ Over g φ.toRingHom := by
  obtain ⟨_,g,fr⟩ := Line.at_rational (t := p) (v := line (some a)) l (deg_pl_ue_eq_one a)
  refine ⟨g,fr,fun c => ?_⟩
  have act := constants_at (t := p) (v := line (some a))
    RatFuncLinearPrimes.isFunField l fr _ (finite_constant (F := F) (p := p) c)
  rw [show (line (some a)).deg = 1 from deg_pl_ue_eq_one a,pow_one] at act
  change g (coeff K Ω₀ c) = coeff K Ω₀ (φ c)
  rw [act,pow,coeff,coeff,map_pow,map_pow]

end CatLib.Frobenius.Gln.TameLine
