/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:40:28 +08:00
-/
import integrations.gln.FiniteLineQuotients
import integrations.gln.ControlledCompanion

/-! # Detecting the exceptional places of a polynomial line by its roots -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open Polynomial RatFuncValuations RatFuncLinearPrimes RatFuncFinitePlaces
open External.Companion.Affine External.Companion.Affine.NormalExtension
open FunctionFieldLFunctionRoots₂
variable {F K B : Type} [Field F] [Finite F] [Field K] [IsAlgClosed K] [Algebra F K]
    {t : ℕ} [Fact t.Prime] [CharP F t] {b : B → F} {f : F[X]}
local notation "Ω₀" => Cl (RatFunc F)

def Covers (K : Type) [Field K] [Algebra F K] (b : B → F) (f : F[X]) : Prop :=
  ∀ c : K, aeval c f = 0 → ∃ i, c = algebraMap F K (b i)

include t in
theorem Covers.prime (cover : Covers K b f) {u : Line.Pr F} (m : f ∈ u.asIdeal) :
    ∃ i, X - C (b i) ∈ u.asIdeal := by
  obtain ⟨d,P,rfl⟩ := Line.exists_node t u
  let j : Ext F t d →ₐ[F] K := IsAlgClosed.lift
  have e : aeval (j P.gen) f = 0 := by rw [aeval_algHom_apply,(Line.mem_node P).mp m,map_zero]
  obtain ⟨i,z⟩ := cover _ e
  have h := j.injective (z.trans (j.commutes _).symm)
  exact ⟨i,(Line.mem_node P).mpr (by rw [map_sub,aeval_X,aeval_C,h,sub_self])⟩

omit [Fact t.Prime] [CharP F t] in
theorem place_below {W : ValuationSubring (Cl (RatFunc F))} (ne : W ≠ ⊤) :
    ∃ v : PadicSections.B.HPlace F (RatFunc F), HE.below W = v.val :=
  ⟨⟨HE.below W,valuation_mem (algebraMap F (RatFunc F)) _,
    fun h => ne (valuationSubring_eq_top_of_comap_eq_top₃ W h)⟩,rfl⟩

omit [Fact t.Prime] [CharP F t] in
theorem finite_place {W : ValuationSubring (Cl (RatFunc F))} (ne : W ≠ ⊤)
    (m : coord F Ω₀ ∈ W) :
    ∃ u : Line.Pr F, HE.below W = (pl (some u)).val := by
  obtain ⟨v,hv⟩ := place_below ne
  obtain ⟨_|u,e⟩ := pl_surjective₃ v
  · rw [e] at hv
    change (RatFunc.X : RatFunc F) ∈ HE.below W at m
    rw [hv] at m
    change wv none (RatFunc.X : RatFunc F) ≤ 1 at m
    rw [show (RatFunc.X : RatFunc F) = RatFunc.X - RatFunc.C (0 : F) by simp,wv_none_X_sub_C] at m
    simp at m
  exact ⟨u,hv.trans (congrArg Subtype.val e)⟩

include t in
theorem Covers.outside (cover : Covers K b f) {W : ValuationSubring (Cl (RatFunc F))}
    {u : Line.Pr F} (hw : HE.below W = (pl (some u)).val)
    (h : ∀ i, ¬W.valuation (coord F _ - coeff F _ (b i)) < 1) : f ∉ u.asIdeal := by
  intro m
  obtain ⟨i,e⟩ := cover.prime (t := t) m
  apply h i
  unfold coord coeff
  rw [← map_sub,← valuation_comap_algebraMap_lt_one_iff₂]
  change (HE.below W).valuation (RatFunc.X - RatFunc.C (b i)) < 1
  rw [hw,(pl_valuation_isEquiv_wv _).lt_one_iff_lt_one,lin,wv_some_polynomial_lt_one_iff]
  exact e

end TameLine
end CatLib.Frobenius.Gln
