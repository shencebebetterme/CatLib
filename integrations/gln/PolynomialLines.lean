/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:56:32 +08:00
-/
import integrations.gln.PolynomialCuts
import CatLib.FusionCategory.Frobenius.AffinePoints

/-! # Frobenius on polynomial curves

Use only the map on the absolute Galois group of the rational function
field, its ramification and its value on finite closed points. There
is no assumption on the size of the image, its behavior on finite
quotients, or the degrees and number of points to interpolate.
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

variable {k J A U : Type} [Field k] [Finite k] [Finite J] [Group A] [TopologicalSpace A]
  [Group U] {j : A →* U} {p t ℓ : ℕ} [Fact t.Prime] [CharP k t]
  {D : MvPolynomial J k} {C : Classes D t A} {f : J → k[X]} {nz : MvPolynomial.aeval f D ≠ 0}

/-- Every finite place is the minimal polynomial of a generator in
the chosen finite extension of that degree. -/
theorem exists_node (t : ℕ) [Fact t.Prime] [CharP k t] (u : Pr k) :
    ∃ (n : ℕ+) (P : PowerBasis k (Ext k t n)), node P = u := by
  have pr : Prime (gn u) := by
    rw [← Ideal.span_singleton_prime (primeGenerator_ne_zero u),span_primeGenerator_eq_asIdeal]
    exact u.isPrime
  have : Fact (Irreducible (gn u)) := ⟨pr.irreducible⟩
  let P := AdjoinRoot.powerBasis (primeGenerator_ne_zero u)
  let n : ℕ+ := ⟨P.dim,P.dim_pos⟩
  let e := FiniteField.algEquivExtension k t n.val (AdjoinRoot (gn u)) P.finrank
  refine ⟨n,P.map e,IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
  ext a
  rw [mem_node,PowerBasis.map_gen,aeval_algHom_apply,map_eq_zero_iff _ e.injective]
  change aeval (AdjoinRoot.root (gn u)) a = 0 ↔ _
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero,← Ideal.mem_span_singleton,
    span_primeGenerator_eq_asIdeal]

/-- Specialization along one polynomial map into the given principal open. -/
structure Pullback (C : Classes D t A) (j : A →* U) (f : J → k[X])
    (nz : MvPolynomial.aeval f D ≠ 0) where
  map : GK (RatFunc k) →* A
  cont : Continuous map
  outside : ∀ v ∉ cut nz, (places k (RatFunc k)).Unramified map v
  tame : FiniteTame (cut nz) (j.comp map)
  value : ∀ (n : ℕ+) (P : PowerBasis k (Ext k t n)) (x : Point D t n),
    (∀ i, aeval P.gen (f i) = x.val i) →
    ∃ g ∈ (places k (RatFunc k)).frobenius (pl (some (node P))), IsConj (map g) (C.frob n x)

namespace Pullback
variable (L : Pullback C j f nz)

/-- Converting a closed point to a rational point uses exactly the
power of Frobenius specified by its residue degree. -/
theorem images (b : ∃ n : ℕ+, Nonempty (Point D t n)) (d : ℕ) (hd : 0 < d)
    (y : Rankin.Point k (RatFunc k) (B2.sS (cut nz)) d) :
    ∃ a ∈ (C.tests b).points d, y.Represents L.map a := by
  obtain ⟨u,hv,good⟩ := good_place nz (v := y.v) (mt LocalFactorRoots.mS.mpr y.mem)
  obtain ⟨n,P,rfl⟩ := exists_node t u
  have dv : y.v.deg = n.val := by rw [hv,node_degree,dim]
  let x : Point D t n := ⟨fun i => aeval P.gen (f i),by
    rw [← Affine.pullback_value P.gen (f := f) (fun i => rfl)]
    exact mt (mem_node P).mpr good⟩
  obtain ⟨g,hg,a⟩ := L.value n P x (fun _ => rfl)
  have h : g ∈ (places k (RatFunc k)).frobenius y.v := hv.symm ▸ hg
  have m := Nat.div_pos (Nat.le_of_dvd hd y.dvd) (Nat.pos_of_dvd_of_pos y.dvd hd)
  obtain ⟨z,hz,c⟩ := (C.lists b).extend n.val n.pos _ (C.represents b x) _ m
  rw [← dv,Nat.mul_div_cancel' y.dvd] at hz
  exact ⟨z,hz,g,h,(a.pow _).trans c.symm⟩

variable [Fact p.Prime]

def slice (b : ∃ n : ℕ+, Nonempty (Point D t n)) (hp : (p : k) ≠ 0) :
    Slice (C.tests b) p (Nat.card k) (MvPolynomial.aeval f D).natDegree where
  k := k
  K := RatFunc k
  global := ratFunc_isFunField k
  hp := hp
  card := rfl
  map := L.map
  cont := L.cont
  omitPlaces := cut nz
  nonempty := ⟨_,infinity nz⟩
  complexity := fun _ g => complexity nz g
  images := L.images b

theorem through (b : ∃ n : ℕ+, Nonempty (Point D t n)) (hp : (p : k) ≠ 0)
    (n : ℕ+) (P : PowerBasis k (Ext k t n)) (x : Point D t n)
    (h : ∀ i, aeval P.gen (f i) = x.val i) :
    (L.slice b hp).Through n.val (C.frob n x) := by
  have r := Affine.pullback_value P.gen h D
  have good := node_good nz P (r.symm ▸ x.property)
  have v : (pl (some (node P))).deg = n.val := (node_degree P).trans (dim P)
  let y : Rankin.Point k (RatFunc k) (B2.sS (cut nz)) n :=
    ⟨pl (some (node P)),mt LocalFactorRoots.mS.mp good,by rw [v]⟩
  obtain ⟨g,hg,c⟩ := L.value n P x h
  refine ⟨y,g,hg,?_⟩
  change IsConj (L.map g ^ (n.val / (pl (some (node P))).deg)) _
  rw [v,Nat.div_self n.pos,pow_one]
  exact c

end Pullback


/-- Realizations for polynomial maps suffice. Both coefficient primes
can be chosen after constructing the maps. -/
def PolynomialMaps (C : Classes D t A) (j : A →* U) : Prop :=
  ∀ (f : J → k[X]) (nz : MvPolynomial.aeval f D ≠ 0), Nonempty (Pullback C j f nz)

omit [Finite J] in
theorem away [Fact ℓ.Prime] (h : ℓ ≠ t) : ¬ ℓ ∣ Nat.card k := by
  let := Fintype.ofFinite k
  obtain ⟨n,_,e⟩ := FiniteField.card k t
  rw [← Nat.card_eq_fintype_card] at e
  rw [e]
  have u := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
    (mt (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)
  exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp (u.pow_right _)

theorem PolynomialMaps.interpolation [Fact p.Prime] [Fact ℓ.Prime]
    (h : PolynomialMaps C j) (b : ∃ n : ℕ+, Nonempty (Point D t n))
    (hp : p ≠ t) (hl : ℓ ≠ t) : Interpolation (C.tests b) p ℓ j := by
  have no : (p : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k t]
    exact fun e => hp (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp e).symm)
  refine ⟨Nat.card k,D.totalDegree,Finite.one_lt_card,away hl,?_⟩
  intro S w ne data
  obtain ⟨f,nz,bound,all⟩ := C.interpolate_points S w ne data
  obtain ⟨L⟩ := h f nz
  refine ⟨(L.slice b no).weaken bound,?_,L.outside,L.tame.tame⟩
  intro n hn
  obtain ⟨pos,P,x,e,t⟩ := all n hn
  rw [← e]
  exact L.through b no _ P x t

open Lean in
run_cmd do
  for name in [``Affine.through_open, ``Affine.Classes.interpolate_points, ``degree,
      ``complexity, ``exists_node, ``Pullback.images,
      ``Pullback.through, ``PolynomialMaps.interpolation] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
