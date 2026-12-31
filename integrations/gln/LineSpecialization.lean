/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:41:17 +08:00
-/
import integrations.gln.LineExceptions

/-! # Specialization of a polynomial line at a rational parameter -/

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
variable {F k J A : Type} [Field F] [Field k] [Finite F] [Group A] [TopologicalSpace A]
    {M : NormalExtension (MvPolynomial J k)} {π : M.G →* A} {D : MvPolynomial J k}
    {t : ℕ} [Fact t.Prime] [CharP F t] {Y : MvPolynomial J k →+* F[X]}

def genericLine (Y : MvPolynomial J k →+* F[X]) : MvPolynomial J k →+* RatFunc F :=
  (algebraMap F[X] (RatFunc F)).comp Y

def fiberAt (Y : MvPolynomial J k →+* F[X]) (a : F) : MvPolynomial J k →+* F :=
  (evalRingHom a).comp Y

omit [Finite F] [Fact t.Prime] [CharP F t] in
theorem good {u : Line.Pr F} (m : Y D ∉ u.asIdeal) :
    CurveMap.Good D (genericLine Y) (pl (some u)) := by
  refine ⟨fun z => wv_some_polynomial_le_one u (Y z),?_⟩
  apply le_antisymm (((pl (some u)).val.valuation_le_one_iff _).mpr
    (wv_some_polynomial_le_one u (Y D)))
  rw [← not_lt,(pl_valuation_isEquiv_wv _).lt_one_iff_lt_one]
  exact mt (wv_some_polynomial_lt_one_iff u _).mp m

omit [Finite F] [Fact t.Prime] [CharP F t] in
theorem mem_ue (a : F) (f : F[X]) : f ∈ (ue a).asIdeal ↔ f.eval a = 0 :=
  Ideal.mem_span_singleton.trans dvd_iff_isRoot

omit [Finite F] [Fact t.Prime] [CharP F t] in
theorem good_at {a : F} (m : fiberAt Y a D ≠ 0) :
    CurveMap.Good D (genericLine Y) (line (some a)) :=
  good (u := ue a) (mt (mem_ue a _).mp m)

omit [Finite F] [Fact t.Prime] [CharP F t] in
theorem nonzero (m : Y D ≠ 0) : genericLine Y D ≠ 0 := fun h =>
  m ((map_eq_zero_iff (algebraMap F[X] (RatFunc F)) (IsFractionRing.injective _ _)).mp h)

omit [Finite F] [Fact t.Prime] [CharP F t] in
theorem at_residue {W : ValuationSubring (Cl (RatFunc F))} {a : F}
    (e : HE.below W = (pl (some (ue a))).val) (f : F[X]) :
    Line.poly_res e f = Line.poly_res e (C (f.eval a)) := by
  rw [← sub_eq_zero,← map_sub,Line.poly_zero,mem_ue]
  simp

include t in
theorem specialization (T : Specialization π (genericLine Y) (Cl (RatFunc F)))
    (u : M.Unramified D π) (a : F) (m : fiberAt Y a D ≠ 0)
    (g) (h : g ∈ (places F (RatFunc F)).frobenius (line (some a))) :
    IsConj (T.map g) (π (M.atPoint (fiberAt Y a)).g)⁻¹ := by
  obtain ⟨W,e,x,fr,rfl⟩ := h
  obtain ⟨z,q,d⟩ := T.lift x
  have r := CurveMap.regular (good_at m) e
  have l : HE.below W = (pl (some (ue a))).val := e
  have sz := (Line.at_rational (t := t) (v := line (some a)) e (deg_pl_ue_eq_one a)).1
  rw [map_inv,← q]
  have k := u.frob_class m (M.atPoint _) ((Line.poly_res l).comp C) (T.reduce W r)
    (m := 1) (b := z) (fun f => by
      have eq : T.reduce W r (algebraMap _ _ f) = Line.poly_res l (Y f) := by
        apply congrArg (IsLocalRing.residue W)
        apply Subtype.ext
        exact T.above f
      exact eq.trans (at_residue l _)) (fun s => by
        rw [pow_one,← sz]
        exact T.frob_reduce W r d fr.2 s)
  rwa [pow_one] at k

end TameLine
end CatLib.Frobenius.Gln
