/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:05:33 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.LocalComparison
import integrations.gln.ParabolicDetection
import integrations.gln.CurveBounds

/-! # Parabolic rigidity across coefficient places on an affine chart

The test loops are required to come from curve inertia, and curves
through finite quotients must meet only the specified cyclic subgroups
up to conjugacy. No exponent bound is imposed on tame inertia.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension adicCocycles
variable {J k V Q U W : Type} [Field k] [Finite k] [Finite J]
  {D : MvPolynomial J k} {M : NormalExtension (MvPolynomial J k)} {C : Constants M k}
  {p ℓ m : ℕ} [Fact ℓ.Prime] [Fact m.Prime] [Fact p.Prime] [CharP k p]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl m}
  [Group Q] [Group U] [Group W] [TopologicalSpace Q] [TopologicalSpace U] [TopologicalSpace W]
  [CompactSpace Q] [T2Space Q] [T2Space U] [IsTopologicalGroup U]
  [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W] [IsTopologicalGroup W]
  {i : Q →* U} {j : W →* Q} {E : Set Q}
variable (X : OpenChart C D) {s : X.B →* Q} {t : X.A →* U} {a : X.A}
  {ρ τ : Representation ℂ U V} {G : Type} [Group G] [Group.FG G] {f : G →* Q}
  (b : ∃ n : ℕ+, Nonempty (Point D p n))

theorem affine_rigidity_transfer
    (hl : ℓ ≠ p) (hm : m ≠ p)
    (F : FrobeniusMap X.i i s t) (onto : Surjective t) (covers : OnCovers p s)
    (tame : M.TameCurves D p X.π t)
    (deg : X.d a = External.Companion.frobenius)
    (dense : DenseRange f) (cj : Continuous j) (fi : j.range.FiniteIndex)
    (marks : ∀ x ∈ E, Covered (s '' X.loops ⊤) x)
    (comp : X.inclusion.ComparesBounds κ.toRingHom ι.toRingHom
      ((X.unramified.classes p).tests b).forward a (middleRadius (Nat.card k)))
    (detect : ParabolicCurves i j (t '' ((X.unramified.classes p).tests b).forward) E p (Nat.card k) (t a))
    (c : PureSimple i (t '' ((X.unramified.classes p).tests b).forward) κ ρ)
    (d : PureSimple i (t '' ((X.unramified.classes p).tests b).forward) ι τ)
    (poly : ∀ x ∈ t '' ((X.unramified.classes p).tests b).forward, (ρ x).charpoly = (τ x).charpoly)
    (rigid : LocalRigid κ.toRingHom (pull (ρ.linHom ρ) i) E) :
    LocalRigid ι.toRingHom (pull (τ.linHom τ) i) E := by
  have := finite_adicH1 (α := pull (τ.linHom τ) i) dense (d.cont.linHom.comp F.target.continuous)
  apply detect.rigid F.target cj fi hm d.cont.linHom (traceForm τ)
    (fun x hx => (d.pure x hx).adjoint)
  apply F.below_descends
  have ir := irreducible_of_pull _ c.irr
  have := irreducible_of_pull _ d.irr
  apply comp (F.cont c.cont.linHom) (F.cont d.cont.linHom)
    (.of_surjective onto (adjoint_projections inferInstance))
    (.of_surjective onto (adjoint_projections inferInstance))
    (fun x m => (c.pure _ ⟨x,m,rfl⟩).adjoint) (fun x m => (d.pure _ ⟨x,m,rfl⟩).adjoint)
    (fun x m => adjoint_match (poly _ ⟨x,m,rfl⟩))
  apply below_of_affine_rigidity X b hl deg ((traceForm ρ).pullForm t)
    (F.cont c.cont.linHom) (fun y hy w => Units.ext (show (ρ.linHom ρ) (t (X.π y)) = 1 by
      rw [tame y hy w,map_one]))
    (fun x m => (c.pure _ ⟨x,m,rfl⟩).adjoint)
  rw [F.agrees]
  exact covers.local_pull ⟨Fact.out,F.geom,F.surj,covers.retains⟩
    ((Nat.coprime_primes Fact.out Fact.out).mpr hl) (c.cont.linHom.comp F.target.continuous)
    (rigid.of_covered (c.cont.linHom.comp F.target.continuous) marks)

open Lean in
run_cmd do
  for name in [``affine_rigidity_transfer] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
