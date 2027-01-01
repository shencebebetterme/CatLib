/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:37:47 +08:00
-/
import integrations.gln.LabelDetection

/-! # Detecting parabolic cohomology with controlled inertia in the ordered cover

The arithmetic class and the local test use the same specialization.
The twist may vary with the place and may have infinite image.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Specialization Arrangement Arrangement.Diagonal
open External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Sphere RootFrame
open Polynomial IsLocalRing RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
open SpecializationValuationComparison
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p : ℕ} {w : Fin n → I} {k K : Type}
    [Field k] [Finite k] [Field K] [Algebra (AlgebraicClosure k) K] [IsAlgClosed K]
    [Fact p.Prime] [CharP k p] {W : ValuationSubring (Cl (RatFunc k))}
    {M : Detectors.Frame (colorConstants w k) K} {Y : RootFrame (colorExtension w k)}

local notation "𝕜" => AlgebraicClosure k

open LocalFactorRoots

theorem marked_curves {hn : (n:𝕜) ≠ 0}
    {q : stabilizer w →* (colorChart w k).tameGroup p}
    (mark : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (size : 3 ≤ n) (big : n < p) (count : n ≤ Nat.card k)
    (large : Nat.card (Option (Edge n)) < Nat.card k)
    (b : ∃ d : ℕ+, Nonempty (Affine.Point (divisor w k) p d))
    {φ : (colorChart w k).tameGroup p ≃ₜ* (colorChart w k).tameGroup p}
    (A : (colorChart w k).TameAction p φ) (U : ArithmeticAction φ) :
    ParabolicCurves U.embed (labelTame Y p)
      (A.j U '' (((colorChart w k).unramified.classes p).tests b).forward)
      (q '' twists (stabilizer w)) p (Nat.card k) U.lift := by
  intro N
  let v : Line.Place k := pl none
  obtain ⟨W,e⟩ := RankOneTwistsMain.up1 v.val
  have one : v.deg = 1 := deg_none
  obtain ⟨_,a,fr⟩ := Line.at_rational (t := p) (v := v) e one
  have global := ratFunc_isFunField k
  have pow := constants_at (t := p) global (v := v) e fr
  rw [one,pow_one] at pow
  obtain ⟨f,T,s,c,nz,u,eq,full⟩ := ordered_detection Y size big count large a pow N
  let t := (A.j U).comp ((forgetLabels Y).comp T.map)
  have ct : Continuous t := (A.cont U).comp (continuous_subtype_val.comp T.cont)
  have da : U.right (t a) = External.Companion.frobenius := by
    have z := ordered_degrees (p := p) T nz a 1 (by simpa only [pow_one] using pow)
    rw [pow_one] at z
    exact (A.right U _).trans z
  refine ⟨k,RatFunc k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    global,1,t,s,B2.sS (Line.cut nz),a,one_pos,(pow_one _).symm,u,ct,?_,full,
    (Line.cut nz).finite_toSet.image _,pow,⟨U.left (t a),?_⟩,?_,?_,?_⟩
  · intro g
    simp only [t,MonoidHom.comp_apply,eq]
    exact A.on_geom U (forgetGeometric Y (s g))
  · rw [pow_one]
    unfold ArithmeticAction.lift
    rw [← da]
    exact SemidirectProduct.mk_eq_inl_mul_inr (U.right (t a)) (U.left (t a))
  · rintro g ⟨y,hy,iy⟩
    obtain ⟨x,hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) hy.1
    have o : x ∉ Line.cut nz := fun m => hy.2 (hx ▸ mS.mpr m)
    have r := Line.outside T (labelChart Y).unramified nz x o g ⟨y,hx.symm,iy⟩
    simp only [t,MonoidHom.comp_apply,r,map_one]
  · intro V off g hg
    obtain ⟨x,hx,i⟩ := ordered_frobenius T count b nz off hg
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    simpa only [t,MonoidHom.comp_apply,map_inv] using (A.j U).map_isConj i
  intro g m
  exact covered_line T mark size c nz _ (eq g) m

open Lean in
run_cmd do
  for name in [``marked_curves] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
