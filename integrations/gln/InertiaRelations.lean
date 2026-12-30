/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:28:16 +08:00
-/
import integrations.gln.BranchTests
import CatLib.FusionCategory.Frobenius.WildResidues

/-! # Relations coming from an arbitrary puncture

In the open group the local Frobenius identity is needed only up to
a pro-characteristic element. On the quotient a bound on inertia
gives purity at this very lift, including for non-rational places.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical

variable {A U B : Type} [Group A] [TopologicalSpace A] [Group U] [TopologicalSpace U]
    [Group B] {p ℓ t q : ℕ} {D : Set A} {d : A →* ProInt} {j : A →* U}
    {x : A} {i : B →* A} {a : A}

/-- A local relation, including the degree of the place over the base field. -/
def Puncture (j : A →* U) (D : Set A) (d : A →* ProInt) (p ℓ t q : ℕ) (x : A) : Prop :=
  ∃ (C : PuncturedTest j D p ℓ) (v : P C.k C.K) (w : ValuationSubring (Cl C.K))
    (h : GK C.K) (n : ℕ), CharP C.k t ∧ below w = v.val ∧ InertAt h w ∧ C.map h = x ∧
      0 < n ∧ Nat.card (IsLocalRing.ResidueField (below w)) = q^n ∧
      ∀ g, FrobAt g w → d (C.map g) = External.Companion.frobenius^n

omit [TopologicalSpace U] in
theorem Puncture.seen (h : Puncture j D d p ℓ t q x) : SeenInertia j D p ℓ x := by
  obtain ⟨C,v,w,h,_,_,s,u,rfl,_⟩ := h
  exact ⟨C,v,h,⟨w,s,u⟩,IsConj.refl _⟩

theorem Puncture.frobenius [Fact t.Prime] (h : Puncture j D d p ℓ t q x)
    (c : Continuous j) (hq : 1 < q) (e : d.ker = i.range)
    (ha : d a = External.Companion.frobenius) :
    ∃ (b : B) (n : ℕ), 0 < n ∧
      Primary t ((x^(q^n))⁻¹ * (i b * a^n * x * (i b * a^n)⁻¹)) ∧
      BoundaryPoint t (j '' D) (j (i b * a^n))⁻¹ := by
  obtain ⟨C,v,w,h,n,ch,s,inn,rfl,pos,size,deg⟩ := h
  have nt : w ≠ ⊤ := by
    rintro rfl
    exact v.2.2 (s.symm.trans below_top_eq_top)
  have : CharP C.K t := charP_of_injective_algebraMap (algebraMap C.k C.K).injective t
  have : Finite (IsLocalRing.ResidueField (below w)) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (Nat.zero_lt_of_lt hq).ne')
  obtain ⟨g,u,r⟩ := exists_frobenius_algClosure_pow_card w 1
  have fr : FrobAt g w := ⟨u,fun z hz => by simpa only [pow_one] using r z hz⟩
  have m : C.map g * (a^n)⁻¹ ∈ d.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,deg g fr,ha,mul_inv_cancel]
  rw [e] at m
  obtain ⟨b,hb⟩ := m
  refine ⟨b,n,pos,?_⟩
  rw [hb,inv_mul_cancel_right]
  constructor
  · have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds _
    have z := isWildInertia_pow_inv_mul_frobenius_conj inn.1 inn.2 fr.1 fr.2
    rw [size] at z
    have wild : Primary t ((h^(q^n))⁻¹ * (g*h*g⁻¹)) := by
      apply (primary_iff _).mpr
      exact fun N => AffineCurveCorrespondences.WildInertiaFrobenius.wildPro t C.global w nt _ z N
        (N.isOpen.mem_nhds N.one_mem)
    simpa only [map_mul,map_inv,map_pow] using wild.map C.map C.cont
  have boundary := C.boundary (t := t) c v (g := g⁻¹) ⟨w,s,g,fr,rfl⟩
  rwa [map_inv,map_inv] at boundary

namespace Line

open External.Companion.Affine Polynomial
open FunctionFieldLFunctionRoots KroneckerEigenvalues RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree

variable {k J : Type} [Field k] [Finite k] [Finite J] [Fact t.Prime] [CharP k t]
  {Z : MvPolynomial J k} {C : Classes Z t A}

/-- The image of inertia along a polynomial curve with bounded, tame
inertia after projection. -/
def OnCurve (C : Classes Z t A) (j : A →* U) (x : A) : Prop :=
  ∃ (f : J → k[X]) (nz : MvPolynomial.aeval f Z ≠ 0)
    (L : Pullback C j f nz) (v : Place k) (g : GK (RatFunc k)),
    g ∈ (places k (RatFunc k)).inertia v ∧ L.map g = x

omit [TopologicalSpace U] in
theorem OnCurve.puncture [Fact p.Prime] [Fact ℓ.Prime]
    (h : OnCurve C j x) (b : ∃ n : ℕ+, Nonempty (Point Z t n))
    (c : Continuous d) (deg : PointDegrees C d) (hp : p ≠ t) (hl : ℓ ≠ t) :
    Puncture j (C.tests b).forward d p ℓ t (Nat.card k) x := by
  obtain ⟨f,nz,L,v,g,⟨w,hw,hg⟩,rfl⟩ := h
  let T := (L.slice b (nonzero (k := k) hp)).punctured (listed_tests (L := C.lists b))
    L.outside L.tame (nonzero (k := k) hl)
  have global := ratFunc_isFunField k
  refine ⟨T,v,w,g,v.deg,inferInstanceAs (CharP k t),hw,hg,rfl,
    place_deg_pos_of_isFunField (Fact.out : t.Prime) global v,
    card_at (t := t) global hw,fun u hu => ?_⟩
  exact L.degrees c deg u v.deg (constants_at global hw hu)

end Line

open Lean in
run_cmd do
  for name in [``Puncture.frobenius, ``Line.OnCurve.puncture] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
