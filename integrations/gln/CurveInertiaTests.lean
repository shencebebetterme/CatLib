/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:12:12 +08:00
-/
import integrations.gln.WildRestrictions

/-! # Curve inertia in the affine chart
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension
namespace CurveMap
variable {J k F K A U : Type} [Field k] [Field F] [Finite F] [Field K] [Algebra F K]
  [Group A] [TopologicalSpace A] [Group U]
  {M : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k}
  {π : M.G →* A} {j : A →* U} {x : MvPolynomial J k →+* K}
  {t r p ℓ : ℕ} {v : P F K} {w : ValuationSubring (Cl K)}

variable [Finite k] [Finite J] [Fact t.Prime] [CharP k t]
    (u : M.Unramified D π) (onto : Function.Surjective π)
    (b : ∃ n : ℕ+, Nonempty (Point D t n))

/-- A punctured curve mapping to the chart. Inertia at all of its
punctures comes from the chart's family of curve inertia groups. -/
structure TestCurve (M : NormalExtension (MvPolynomial J k)) (D : MvPolynomial J k)
    (π : M.G →* A) (t : ℕ) (E : Set A) where
  base : Type
  field : Type
  [fbase : Field base]
  [finite : Finite base]
  [char : CharP base t]
  [fld : Field field]
  [alg : Algebra base field]
  global : B.IsFunField base field
  map : GK field →* A
  cont : Continuous map
  cut : Finset (P base field)
  outside : ∀ v ∉ cut, (places base field).Unramified map v
  images : ∀ v ∉ cut, ∀ g ∈ (places base field).frobenius v, map g ∈ E
  inertia : ∀ v, ∀ g ∈ (places base field).inertia v, ∃ z ∈ M.curveInertia D, π z = map g
  degrees : ∀ (C : NormalExtension.Constants M k) (a : A →* ProInt),
    (∀ z, a (π z) = C.degree z) → ∀ v : P base field, ∃ n : ℕ, 0 < n ∧
      ∀ w : ClosureValuationSubring field, below w = v.val →
      Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ^ n ∧
      ∀ g, FrobAt g w → a (map g) = External.Companion.frobenius ^ n

attribute [instance] TestCurve.fbase TestCurve.finite TestCurve.char TestCurve.fld TestCurve.alg

include onto in
theorem test (c : Continuous π) {z : M.G} (hz : z ∈ M.curveInertia D) :
    ∃ (T : TestCurve M D π t ((u.classes t).tests b).forward)
      (v : P T.base T.field) (g : GK T.field),
      g ∈ (places T.base T.field).inertia v ∧ π z = T.map g := by
  obtain ⟨K,_,⟨F,_,_,_,global⟩,x,y,w,g,nz,above,nt,i,l,act⟩ := hz
  have fg : B.IsFunField F K := global
  obtain ⟨ι,_⟩ := map_constants (x.comp MvPolynomial.C) fg.2.2
  have : CharP F t := charP_of_injective_ringHom ι.injective t
  obtain ⟨d,size⟩ := relative_degree ι
  let v : P F K := ⟨below w,valuation_mem _ _,nt⟩
  obtain ⟨T,ht⟩ := u.specialize_at c x nz y above
  obtain ⟨z',q,act'⟩ := T.lift g
  have ne : y (algebraMap _ _ D) ≠ 0 := by
    rw [above]
    exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr nz
  have eq : π z = T.map g := (u.eq ne (a := z) (b := z')
    (fun s => by rw [act,← ht,act'])).trans q
  let bad := (Filter.eventually_cofinite.mp (good_cofinite fg nz)).toFinset
  have ok (z : P F K) (hz : z ∉ bad) : Good D x z :=
    of_not_not (fun m => hz (Set.Finite.mem_toFinset _ |>.mpr m))
  refine ⟨⟨F,K,fg,T.map,T.cont,bad,fun v hv => unramified T u (ok v hv),
    fun v hv => images fg size T u onto b (ok v hv),
    fun _ _ m => inertia T fg nz m,?_⟩,v,g,⟨w,rfl,i,l⟩,eq⟩
  intro C a deg u
  have pos := (FunctionFieldLFunctionRoots.base_holds _ _ fg).2.2.2.2.2.2.1 u
  exact ⟨d.val * u.deg,Nat.mul_pos d.pos pos.1,fun _ e =>
    ⟨absolute_degree fg size e,fun _ fr => degree T fg size C a deg e fr⟩⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ τ : Representation ℂ A V}
  (hp : p ≠ t) (hl : ℓ ≠ t)
  (c : Continuous π) (d : PlaceContinuous κ.toRingHom ρ) (e : PlaceContinuous ι.toRingHom τ)
  (pure : ∀ y ∈ ((u.classes t).tests b).forward, PureAt ρ y)
  (poly : ∀ y ∈ ((u.classes t).tests b).forward, (ρ y).charpoly = (τ y).charpoly)

include onto hp hl c d e pure poly in
theorem unipotent {z : M.G} (hz : z ∈ M.curveInertia D) :
    IsNilpotent (ρ (π z) - 1) ↔ IsNilpotent (τ (π z) - 1) := by
  obtain ⟨T,v,g,hg,q⟩ := test u onto b c hz
  have a : OpenPure T.cut (pull ρ T.map) := by
    refine ⟨?_,fun w hw x hx => pure _ (T.images w hw x hx)⟩
    intro w hw x hx
    change ρ (T.map x) = 1
    rw [T.outside w hw x hx,map_one]
  have a' : OpenPure T.cut (pull τ T.map) := by
    constructor
    · intro w hw x hx
      change τ (T.map x) = 1
      rw [T.outside w hw x hx,map_one]
    intro w hw x hx y hy
    change y ∈ (τ (T.map x)).charpoly.roots at hy
    rw [← poly _ (T.images w hw x hx)] at hy
    exact a.pure w hw x hx y hy
  rw [q]
  exact curveTheorems.factors.unipotent_iff T.global (Line.nonzero hp) (Line.nonzero hl)
    (d.comp T.cont) (e.comp T.cont) a a' (fun w hw x hx => poly _ (T.images w hw x hx))
    v g hg

include onto hp hl c d e pure poly in
theorem tame [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (h : M.TameCurves D t π ρ.asGroupHom) : M.TameCurves D t π τ.asGroupHom := by
  intro z m a
  have s : ρ (π z) = 1 := congrArg Units.val (h z m a)
  have w := (unipotent u onto b hp hl c d e pure poly m).mp
    (by rw [s,sub_self]; exact ⟨1,pow_one _⟩)
  have cop := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
    (mt (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hl)
  exact Units.ext (Inertia.primary_trivial cop e a w (Fact.out : t.Prime).pos)

end CurveMap

open Lean in
run_cmd do
  for name in [``CurveMap.test, ``CurveMap.unipotent, ``CurveMap.tame] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
