/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:05:38 +08:00
-/
import integrations.gln.BranchTests
import CatLib.FusionCategory.Frobenius.AffineRamification
import AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.PlaceBelow

/-! # Specializing a polynomial parametrization at a finite place

We compare the residue at a lift of the parameter prime with evaluation
at a generator of the prescribed finite field. This makes the Frobenius
calculation independent of the choice of residue field model.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Line
open External.Companion External.Companion.Affine Polynomial
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open scoped Classical

open Affine.NormalExtension

variable {k J A : Type} [Field k] [Group A] [TopologicalSpace A]
  {P : NormalExtension (MvPolynomial J k)} {π : P.G →* A}
  {f : J → k[X]} {u : Pr k} {w : ValuationSubring (Cl (RatFunc k))}

def parameter (f : J → k[X]) : MvPolynomial J k →+* RatFunc k :=
  (algebraMap k[X] (RatFunc k)).comp (MvPolynomial.aeval f).toRingHom

theorem poly_mem (hw : below w = (pl (some u)).val) (a : k[X]) :
    algebraMap (RatFunc k) _ (algebraMap k[X] (RatFunc k) a) ∈ w := by
  change algebraMap k[X] (RatFunc k) a ∈ below w
  rw [hw]
  exact wv_some_polynomial_le_one u a

def poly_res (hw : below w = (pl (some u)).val) : k[X] →+* IsLocalRing.ResidueField w :=
  (IsLocalRing.residue w).comp (((algebraMap (RatFunc k) (Cl (RatFunc k))).comp
    (algebraMap k[X] _)).codRestrict w (poly_mem hw))

theorem poly_zero (hw : below w = (pl (some u)).val) (a : k[X]) :
    poly_res hw a = 0 ↔ a ∈ u.asIdeal := by
  rw [poly_res,RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,w.valuation_lt_one_iff]
  change w.valuation (algebraMap (RatFunc k) _ (algebraMap k[X] (RatFunc k) a)) < 1 ↔ _
  rw [← FunctionFieldLFunctionRoots₂.valuation_comap_algebraMap_lt_one_iff₂]
  change (below w).valuation (algebraMap k[X] (RatFunc k) a) < 1 ↔ _
  rw [hw,(pl_valuation_isEquiv_wv (some u)).lt_one_iff_lt_one,wv_some_polynomial_lt_one_iff]

theorem embed_residue {E : Type} [Field E] [Algebra k E] (B : PowerBasis k E)
    (hw : below w = (pl (some (node B))).val) :
    ∃ i : E →+* IsLocalRing.ResidueField w, ∀ a : k[X], poly_res hw a = i (aeval B.gen a) := by
  let q := (aeval (R := k) B.gen).toRingHom
  have h : Function.Surjective q := by
    intro y
    obtain ⟨f,hf⟩ := B.exists_eq_aeval' y
    exact ⟨f,hf.symm⟩
  have e : RingHom.ker q ≤ RingHom.ker (poly_res hw) :=
    fun a ha => (poly_zero hw _).mpr ((mem_node B).mpr ha)
  exact ⟨q.liftOfSurjective h ⟨_,e⟩,fun a => (q.liftOfSurjective_comp_apply h ⟨_,e⟩ a).symm⟩

theorem regular (hw : below w = (pl (some u)).val) (a : MvPolynomial J k) :
    algebraMap (RatFunc k) _ (parameter f a) ∈ w :=
  poly_mem hw (MvPolynomial.aeval f a)

variable (T : Specialization π (parameter f) (Cl (RatFunc k)))

theorem at_prime (hw : below w = (pl (some u)).val) (a : MvPolynomial J k) :
    T.reduce w (regular hw) (algebraMap _ _ a) = poly_res hw (MvPolynomial.aeval f a) := by
  apply congrArg (IsLocalRing.residue w)
  apply Subtype.ext
  exact T.above a

variable {D : MvPolynomial J k} (h : P.Unramified D π) {t : ℕ} [Fact t.Prime] [CharP k t]

include h in
theorem outside (nz : MvPolynomial.aeval f D ≠ 0) (v : Place k) (hv : v ∉ cut nz) :
    (places k (RatFunc k)).Unramified T.map v := by
  obtain ⟨u,rfl,good⟩ := good_place nz hv
  rintro g ⟨w,hw,hg⟩
  apply T.inertia w (regular hw) h _ g hg.2
  rw [at_prime T hw]
  exact mt (poly_zero hw _).mp good

variable [Finite k]

theorem value (n : ℕ+) (B : PowerBasis k (Ext k t n)) (x : Point D t n)
    (hx : ∀ i, aeval B.gen (f i) = x.val i) :
    ∃ g ∈ (places k (RatFunc k)).frobenius (pl (some (node B))),
      IsConj (T.map g) ((h.classes t).frob n x) := by
  obtain ⟨w,hw⟩ := RankOneTwistsMain.up1 (pl (some (node B))).val
  obtain ⟨i,hi⟩ := embed_residue B hw
  have card := card_at (t := t) (ratFunc_isFunField k) hw
  rw [node_degree,dim] at card
  have : Finite (IsLocalRing.ResidueField (below w)) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ Nat.card_pos.ne')
  obtain ⟨g,d,e⟩ := exists_frobenius_algClosure_pow_card w 1
  have fr : FrobAt g w := ⟨d,fun a ha => by simpa only [pow_one] using e a ha⟩
  obtain ⟨b,eq,hb⟩ := T.lift g
  refine ⟨g⁻¹,⟨w,hw,g,fr,rfl⟩,?_⟩
  rw [map_inv,← eq]
  apply h.class_at x i (T.reduce w (regular hw))
  · intro r
    rw [at_prime T hw,hi,Affine.pullback_value B.gen hx]
    rfl
  rw [← card]
  exact T.frob_reduce w (regular hw) hb fr.2

variable {U : Type} [Group U] {j : A →* U} {r : ℕ}

omit [Finite k] in
theorem param_nonzero (nz : MvPolynomial.aeval f D ≠ 0) : parameter f D ≠ 0 :=
  fun z => nz ((map_eq_zero_iff (algebraMap k[X] (RatFunc k))
    (IsFractionRing.injective _ _)).mp z)

omit [Finite k] in
theorem realization (c : Continuous π) (nz : MvPolynomial.aeval f D ≠ 0)
    (u : P.Unramified D π) : Nonempty (Specialization π (parameter f) (Cl (RatFunc k))) :=
  u.specialize c _ (param_nonzero nz) _

/-- Restrict a quotient map to any polynomial curve. -/
def ofSpecialization (t : ℕ) [Fact t.Prime] [CharP k t] (nz : MvPolynomial.aeval f D ≠ 0)
    (h : P.Unramified D π) (a : P.Orders D (j.comp π) r) (hr : 0 < r) (ne : (r : k) ≠ 0) :
    Pullback (h.classes t) j f nz where
  map := T.map
  cont := T.cont
  outside := outside T h nz
  tame := by
    refine ⟨fun v hv g hg => ?_,r,hr,ne,?_⟩
    · rw [MonoidHom.comp_apply,outside T h nz v hv g hg,map_one]
    rintro v _ g ⟨w,_,hg⟩
    exact T.orders (param_nonzero nz) a w g hg.1 hg.2
  value := value T h

theorem polynomial_maps (t : ℕ) [Fact t.Prime] [CharP k t] (c : Continuous π)
    (h : P.Unramified D π) (a : P.Orders D (j.comp π) r) (hr : 0 < r) (ne : (r : k) ≠ 0) :
    PolynomialMaps (h.classes t) j := by
  intro f nz
  obtain ⟨T⟩ := realization c nz h
  exact ⟨ofSpecialization T t nz h a hr ne⟩

/-- No comparison assumption is needed to get polynomial maps on
the arithmetic group defined by geometric point stabilizers. -/
theorem canonical_maps (P : NormalExtension (MvPolynomial J k)) (D : MvPolynomial J k)
    (t : ℕ) [Fact t.Prime] [CharP k t] (hr : 0 < r) (ne : (r : k) ≠ 0) :
    PolynomialMaps ((P.unramified D).classes t) (P.bound D r) :=
  polynomial_maps t (P.continuous_project D) (P.unramified D) (P.bounded D r) hr ne

open Lean in
run_cmd do
  for name in [``embed_residue, ``at_prime, ``outside,
      ``value, ``ofSpecialization, ``polynomial_maps,
      ``canonical_maps] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
