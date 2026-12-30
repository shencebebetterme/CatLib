/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:15:47 +08:00
-/
import AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ChebotarevOnCurves
import AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FactorPurity
import CatLib.FusionCategory.Frobenius.AffineOccurrences
import CatLib.FusionCategory.Frobenius.GenericSpecialization

/-! # Chebotarev for the point lists on an affine chart

Apply the higher-dimensional theorem at the generic point of a
polynomial ring. Restriction to the chosen normal extension identifies
these Frobenius elements with occurrences in the quotient. Inversion
changes the arithmetic convention to the geometric one.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open LocalSystemEquidistribution FrobeniusElementExistence₄
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open scoped Classical

variable {k J A : Type} [Field k] [Finite k] [Finite J]
  {t : ℕ} [Fact t.Prime] [CharP k t] {D : MvPolynomial J k}
  [Group A] [TopologicalSpace A] {P : NormalExtension (MvPolynomial J k)}
  {π : P.G →* A}

omit [Finite k] in
private theorem nice_affine (nz : D ≠ 0) : Nice k _ D :=
  ⟨nz,normal_open nz⟩

theorem affine_chebotarev (t : ℕ) [Fact t.Prime] [CharP k t] (nz : D ≠ 0) :
    Dense {g : FractionFieldGaloisGroup (MvPolynomial J k) |
      ∃ n, 1 ≤ n ∧ ∃ z ∈ RationalPointsOfBasicOpen k (AlgebraicClosure k) D n, Frb z n g} := by
  obtain ⟨ℓ,h,prime⟩ := Nat.exists_infinite_primes (t+1)
  have : Fact ℓ.Prime := ⟨prime⟩
  have b : Base k (AlgebraicClosure k) ℓ := by
    refine ⟨inferInstance,inferInstance,?_⟩
    rw [Ne,CharP.cast_eq_zero_iff k t,prime.dvd_iff_eq (Fact.out : t.Prime).ne_one]
    omega
  let z := MvPolynomial.aeval (0 : J → AlgebraicClosure k) (R := k)
  have n := nice_affine (J := J) (k := k) (D := 1) one_ne_zero
  have hz : z ∈ RationalPointsOfBasicOpen k (AlgebraicClosure k) 1 1 := by
    refine ⟨by rw [map_one]; exact one_ne_zero,fun a => ?_⟩
    let := Fintype.ofFinite k
    dsimp [z]
    rw [MvPolynomial.aeval_zero,pow_one,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  obtain ⟨F,e⟩ := exists_Frb_of_mem_PQ pts_holds b n hz
  exact RigI.dense_frobenius_elements cheb_holds b (nice_affine nz)
    (deg_of pts_holds b n hz.1 e)

omit [Finite J] in
theorem occurs_of_frobenius (t : ℕ) [Fact t.Prime] [CharP k t]
    (T : Specialization π (algebraMap _ (FractionRing (MvPolynomial J k)))
      (FractionFieldClosure (MvPolynomial J k))) {g : FractionFieldGaloisGroup (MvPolynomial J k)}
    {d : ℕ+} {z : MvPolynomial J k →ₐ[k] AlgebraicClosure k}
    (hz : z D ≠ 0) (h : Frb z d g) :
    ∃ a, P.Occurs D t d a ∧ π a = T.map g := by
  let R := MvPolynomial J k
  let K := FractionRing R
  let L := FractionFieldClosure R
  obtain ⟨ph,above,fr⟩ := h
  obtain ⟨a,e,act⟩ := T.lift g
  let u : P.S →ₐ[R] L :=
    ⟨T.point,fun r => (T.above r).trans (IsScalarTower.algebraMap_apply R K L r).symm⟩
  let v := u.codRestrict (integralClosure R L) fun s =>
    IsIntegral.map u (Algebra.IsIntegral.isIntegral (R := R) s)
  let y := ph.comp v.toRingHom
  have eq (r : R) : y (algebraMap R P.S r) = z r :=
    (congrArg ph (v.commutes r)).trans (above r)
  let i : Ext k t d →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  refine ⟨a,⟨_,inferInstance,i.toRingHom,y,by rw [eq]; exact hz,?_,?_⟩,e⟩
  · intro c
    exact (eq _).trans ((z.commutes c).trans (i.commutes c).symm)
  intro s
  rw [FiniteField.natCard_extension]
  exact fr (v s) (v (a • s)) (act s).symm

theorem dense_affine [IsTopologicalGroup A] (u : P.Unramified D π) (c : Continuous π)
    (onto : Function.Surjective π) (b : ∃ d : ℕ+, Nonempty (Point D t d)) :
    Dense ((u.classes t).tests b).forward := by
  have nz : D ≠ 0 := by
    obtain ⟨d,⟨x⟩⟩ := b
    intro h
    exact x.property ((congrArg (MvPolynomial.aeval x.val) h).trans (map_zero _))
  obtain ⟨T,st⟩ := u.generic_surjection c onto nz
  have sur : Function.Surjective (fun g => (T.map g)⁻¹) := by
    intro a
    obtain ⟨g,e⟩ := st a⁻¹
    exact ⟨g,(congrArg Inv.inv e).trans (inv_inv a)⟩
  refine (sur.denseRange.dense_image T.cont.inv (affine_chebotarev t nz)).mono ?_
  rintro _ ⟨g,⟨n,hn,z,hz,h⟩,rfl⟩
  obtain ⟨a,ha,e⟩ := occurs_of_frobenius t T (d := ⟨n,hn⟩) hz.1 h
  exact (u.forward_iff onto b _).mpr ⟨_,a,ha,congrArg Inv.inv e⟩

/-- A nonzero polynomial cuts out a nonempty chart over some finite extension. -/
theorem affine_point (t : ℕ) [Fact t.Prime] [CharP k t] (nz : D ≠ 0) :
    ∃ d : ℕ+, Nonempty (Point D t d) := by
  obtain ⟨_,n,hn,z,hz,_⟩ := (affine_chebotarev t nz).nonempty
  let d : ℕ+ := ⟨n,hn⟩
  let i : Ext k t d →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have point (j : J) : ∃ x, i x = z (MvPolynomial.X j) := by
    apply finite_range i.toRingHom
    rw [FiniteField.natCard_extension]
    exact hz.2 _
  choose x e using point
  have u : i.comp (MvPolynomial.aeval x) = z :=
    MvPolynomial.algHom_ext fun j => by rw [AlgHom.comp_apply,MvPolynomial.aeval_X,e]
  exact ⟨d,⟨⟨x,fun bad => hz.1 ((DFunLike.congr_fun u.symm D).trans
    ((congrArg i bad).trans (map_zero _)))⟩⟩⟩

open Lean in
run_cmd do
  for name in [``affine_chebotarev, ``dense_affine, ``affine_point] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
