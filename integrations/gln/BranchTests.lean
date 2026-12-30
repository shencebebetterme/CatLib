/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:13:46 +08:00
-/
import integrations.gln.PolynomialLines
import integrations.gln.GaloisDegree
import integrations.gln.DiskCurves

/-! # Meridians at rational branches of polynomial curves

A polynomial curve can meet a boundary component with arbitrary
multiplicity. One needs to see the prescribed marked element in its
inertia image, up to conjugation. Its Frobenius condition follows from
the degrees on the ordinary points of the chart.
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

variable {k J A B : Type} [Field k] [Finite k] [Finite J] [Group A] [TopologicalSpace A]
  [Group B] {j : A →* B} {p t ℓ : ℕ} [Fact t.Prime] [CharP k t]
  {D : MvPolynomial J k} {C : Classes D t A} {f : J → k[X]} {nz : MvPolynomial.aeval f D ≠ 0}

/-- The listed point classes use geometric Frobenius. -/
def PointDegrees (C : Classes D t A) (d : A →* ProInt) : Prop :=
  ∀ n x, d (C.frob n x) = (External.Companion.frobenius ^ n.val)⁻¹

omit [Finite J] [Finite k] in
theorem nonzero [Fact p.Prime] (hp : p ≠ t) : (p : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k t]
  exact fun e => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp e).symm)

omit [Finite J] in
theorem Pullback.degrees (L : Pullback C j f nz) {d : A →* ProInt} (c : Continuous d)
    (h : PointDegrees C d) : Degrees k t (d.comp L.map) := by
  apply Gln.degrees (ratFunc_isFunField k) (c.comp L.cont) (cut nz)
  intro v hv w hw g hg
  obtain ⟨u,rfl,good⟩ := good_place nz hv
  obtain ⟨n,P,rfl⟩ := exists_node t u
  let x : Point D t n := ⟨fun i => aeval P.gen (f i),by
    rw [← Affine.pullback_value P.gen (f := f) (fun i => rfl)]
    exact mt (mem_node P).mpr good⟩
  obtain ⟨a,ha,z⟩ := L.value n P x (fun _ => rfl)
  have e := frobenius_class (L.outside _ hv) (g := g⁻¹) ⟨w,hw,g,hg,rfl⟩ ha
  have hx := conj_proInt d (e.trans z)
  rwa [map_inv,map_inv,h,inv_inj,← dim P,← node_degree] at hx

include t in
theorem at_rational {v : Place k} {w : ValuationSubring (Cl (RatFunc k))}
    (hw : below w = v.val) (deg : v.deg = 1) :
    Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ∧
      ∃ g, FrobAt g w := by
  have card := card_at (t := t) (ratFunc_isFunField k) hw
  rw [deg,pow_one] at card
  have : Finite (IsLocalRing.ResidueField (below w)) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact Nat.card_pos.ne')
  obtain ⟨g,h,e⟩ := exists_frobenius_algClosure_pow_card w 1
  exact ⟨card,g,h,fun a ha => by simpa only [pow_one] using e a ha⟩

variable {G : Type} [Group G] {S : Set G} {r e : ℕ}
  {M : MarkedFrobenius S r t} {T : M.OpenAction e} {U : M.QuotientAction e}
  {Z : Classes D t T.Total} {x : primeCompletion G t}

/-- Rational branch whose inertia contains a conjugate of the mark.
No assumption on the local Frobenius is necessary. -/
def Branch (Z : Classes D t T.Total) (U : M.QuotientAction e) (x : primeCompletion G t) : Prop :=
  ∃ (f : J → k[X]) (nz : MvPolynomial.aeval f D ≠ 0)
    (L : Pullback Z (M.push T U) f nz) (v : Place k) (w : ValuationSubring (Cl (RatFunc k)))
    (h : GK (RatFunc k)), v.deg = 1 ∧ below w = v.val ∧ InertAt h w ∧
      IsConj (L.map h) (T.embed x)

theorem Branch.disk [Fact p.Prime] [Fact ℓ.Prime] (hp : p ≠ t) (hl : ℓ ≠ t)
    (size : Nat.card k = t^e) (deg : PointDegrees Z T.right)
    (b : ∃ n : ℕ+, Nonempty (Point D t n)) (h : Branch Z U x) :
    DiskCurve M T U (Z.tests b) p ℓ x := by
  obtain ⟨f,nz,L,v,w,i,d,hw,hi,z⟩ := h
  obtain ⟨card,g,hg⟩ := at_rational (t := t) hw d
  have a := L.degrees T.continuous_right deg g v.deg
    (constants_at (ratFunc_isFunField k) hw hg)
  rw [d,pow_one] at a
  let P := (L.slice b (nonzero hp)).punctured (listed_tests (L := Z.lists b))
    L.outside L.tame (nonzero (k := k) hl)
  obtain ⟨u,hu⟩ := isConj_iff.mp z
  let Q : PuncturedTest (M.push T U) (Z.tests b).forward p ℓ := {
    P with
    map := (MulAut.conj u).toMonoidHom.comp P.map
    cont := (continuous_const.mul P.cont).mul continuous_const
    outside := by
      intro y hy a ha
      change u * P.map a * u⁻¹ = 1
      rw [P.outside y hy _ ha,mul_one,mul_inv_cancel]
    images := by
      intro y hy a ha
      obtain ⟨n,hn,c,m,eq⟩ := P.images y hy a ha
      exact ⟨_,hn,c,m,eq.trans (isConj_iff.mpr ⟨u,rfl⟩)⟩
    orders := by
      obtain ⟨s,hs,k⟩ := P.orders
      refine ⟨s,hs,fun y hy a ha => ?_⟩
      change M.push T U (u * P.map (a^s) * u⁻¹) = 1
      rw [map_mul,map_mul,map_inv,k y hy _ ha,mul_one,mul_inv_cancel] }
  refine ⟨Q,v,w,g,i,inferInstanceAs (CharP k t),hw,card.trans size,hg,hi,?_,hu⟩
  exact (conj_proInt T.right (isConj_iff.mpr ⟨u,rfl⟩)).symm.trans a

open Lean in
run_cmd do
  for name in [``Gln.degrees, ``Pullback.degrees, ``Branch.disk] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
