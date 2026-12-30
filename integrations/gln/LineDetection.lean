/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:25:54 +08:00
-/
import integrations.gln.BranchTests
import integrations.gln.GaloisCosets
import integrations.gln.DetectingCurves

/-! # Polynomial curves detect deformations

Interpolate representatives of all conjugacy classes in one arithmetic
quotient. Its geometric image hits the chosen geometric quotient.
The rational point at infinity supplies the single puncture needed
for the weight calculation.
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

open LocalFactorRoots

variable {k J A Q : Type} [Field k] [Finite k] [Finite J] [Group A] [TopologicalSpace A]
  [Group Q] [TopologicalSpace Q] {φ : Q ≃ₜ* Q} {U : ArithmeticAction φ} {j : A →* U.Total}
  {t : ℕ} [Fact t.Prime] [CharP k t] {D : MvPolynomial J k} {C : Classes D t A}
  {f : J → k[X]} {nz : MvPolynomial.aeval f D ≠ 0} (b : ∃ n : ℕ+, Nonempty (Point D t n))

omit [Finite J] in
theorem Pullback.frobenius_point {T : Type} [Group T] {j : A →* T}
    (L : Pullback C j f nz) {w : ClosureValuationSubring (RatFunc k)}
    (hw : IsPlaceOff (B2.sS (cut nz)) w) {g : GK (RatFunc k)} (fr : FrobAt g w) :
    ∃ n : ℕ+, ∃ x : Point D t n, IsConj (L.map g)⁻¹ (C.frob n x) := by
  obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) hw.1
  have o : v ∉ cut nz := fun m => hw.2 (hv ▸ mS.mpr m)
  obtain ⟨u,rfl,good⟩ := good_place nz o
  obtain ⟨n,P,rfl⟩ := exists_node t u
  let x : Point D t n := ⟨fun i => aeval P.gen (f i),by
    rw [← Affine.pullback_value P.gen (f := f) (fun i => rfl)]
    exact mt (mem_node P).mpr good⟩
  obtain ⟨a,ha,e⟩ := L.value n P x (fun _ => rfl)
  have c := frobenius_class (L.outside _ o) (g := g⁻¹) ⟨w,hv.symm,g,fr,rfl⟩ ha
  exact ⟨n,x,by rw [← map_inv]; exact c.trans e⟩

theorem Pullback.points (L : Pullback C j f nz) {w : ClosureValuationSubring (RatFunc k)}
    (hw : IsPlaceOff (B2.sS (cut nz)) w) {g : GK (RatFunc k)} (fr : FrobAt g w) :
    ∃ x ∈ (projectPoints (C.tests b) j).forward, IsConj (j (L.map g))⁻¹ x := by
  obtain ⟨n,x,h⟩ := L.frobenius_point hw fr
  refine ⟨_,⟨_,(C.tests b).mem n.val n.pos _ (C.represents b x),rfl⟩,?_⟩
  rw [← map_inv]
  exact j.map_isConj h

omit [Finite J] in
theorem Pullback.orders (L : Pullback C j f nz) :
    ∃ r : ℕ, 0 < r ∧ ∀ w : ClosureValuationSubring (RatFunc k), w ≠ ⊤ →
      ∀ g, InertAt g w → j (L.map (g^r)) = 1 := by
  obtain ⟨r,hr,_,kill⟩ := L.tame.orders
  refine ⟨r,hr,?_⟩
  intro w nw g hg
  obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) nw
  have m : g ∈ (places k (RatFunc k)).inertia v := ⟨w,hv.symm,hg⟩
  by_cases h : v ∈ cut nz
  · exact kill v h _ m
  rw [map_pow,L.outside v h _ m,one_pow,map_one]

variable [IsTopologicalGroup A] [CompactSpace A]

theorem PolynomialMaps.onto {T : Type} [Group T] {j : A →* T}
    (h : PolynomialMaps C j) (d : Dense (C.tests b).forward)
    (N : OpenNormalSubgroup A) :
    ∃ (f : J → k[X]) (nz : MvPolynomial.aeval f D ≠ 0)
      (L : Pullback C j f nz), FullMod N L.map := by
  obtain ⟨n,hn,a,ha⟩ := (C.lists b).nonempty
  obtain ⟨S,w,m,_,mem,force⟩ := PointClasses.force_quotient (L := C.lists b) d N hn ha
  obtain ⟨f,nz,_,all⟩ := C.interpolate_points S w ⟨n,m⟩ mem
  obtain ⟨L⟩ := h f nz
  refine ⟨f,nz,L,force L.map ?_⟩
  intro i hi
  obtain ⟨u,P,x,e,t⟩ := all i hi
  obtain ⟨g,_,z⟩ := L.value _ P x t
  exact ⟨g,e ▸ z⟩

variable [CompactSpace Q] [T2Space Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q]

theorem PolynomialMaps.detect (h : PolynomialMaps C j) (d : Dense (C.tests b).forward)
    (c : Continuous j) (surj : Function.Surjective j) (deg : PointDegrees C (U.right.comp j)) :
    DetectingCurves U.embed (projectPoints (C.tests b) j).forward t (Nat.card k) U.lift := by
  let infPlace : Place k := pl none
  obtain ⟨w,hw⟩ := RankOneTwistsMain.up1 infPlace.val
  have one : infPlace.deg = 1 := deg_none
  obtain ⟨card,a,fr⟩ := at_rational (t := t) (v := infPlace) hw one
  have global := ratFunc_isFunField k
  have pow := constants_at (t := t) global (v := infPlace) hw fr
  rw [one,pow_one] at pow
  refine ⟨k,RatFunc k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,global,rfl,fun N => ?_⟩
  obtain ⟨M,hit⟩ := geometric_cosets U global a pow N
  obtain ⟨P,p⟩ := quotient_up c surj M
  obtain ⟨f,nz,L,full⟩ := h.onto b d P
  let v := j.comp L.map
  have cv : Continuous v := c.comp L.cont
  have dv : Degrees k t (U.right.comp v) := L.degrees (U.continuous_right.comp c) deg
  obtain ⟨s,u,eq,z⟩ := hit v cv dv (p _ full)
  have da : U.right (v a) = External.Companion.frobenius := by
    simpa only [pow_one,MonoidHom.comp_apply] using dv a 1 (by simpa only [pow_one] using pow)
  have same : v a = U.embed (U.left (v a)) * U.lift :=
    by
      unfold ArithmeticAction.lift
      rw [← da]
      exact SemidirectProduct.mk_eq_inl_mul_inr (U.right (v a)) (U.left (v a))
  refine ⟨v,s,B2.sS (cut nz),w,a,u,cv,eq,z,(cut nz).finite_toSet.image _,
    hw.symm ▸ mS.mpr (infinity nz),hw.symm ▸ infPlace.property.2,fr,card,pow,
    ⟨_,same⟩,?_,fun _ hv _ hg => L.points b hv hg,L.orders⟩
  rintro g ⟨y,hy,iy⟩
  obtain ⟨x,hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) hy.1
  have o : x ∉ cut nz := fun m => hy.2 (hx ▸ mS.mpr m)
  exact L.tame.outside x o _ ⟨y,hx.symm,iy⟩

open Lean in
run_cmd do
  for name in [``PolynomialMaps.onto, ``PolynomialMaps.detect] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
