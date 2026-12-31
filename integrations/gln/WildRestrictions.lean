/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:10:53 +08:00
-/
import integrations.gln.ControlledCompanion
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameCurves
import integrations.gln.TameCompanions

/-! # Wild inertia on test curves and bounds at each precision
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


theorem inertia (T : Specialization π x (Cl K)) (global : B.IsFunField F K) (nz : x D ≠ 0)
    {g : GK K} (hg : g ∈ (places F K).inertia v) :
    ∃ b ∈ M.curveInertia D, π b = T.map g := by
  obtain ⟨w,e,hg⟩ := hg
  obtain ⟨b,q,hb⟩ := T.lift g
  exact ⟨b,⟨K,inferInstance,⟨F,inferInstance,inferInstance,inferInstance,global⟩,x,T.point,
    w,g,nz,T.above,fun h => v.2.2 (e.symm.trans h),hg.1,hg.2,hb⟩,q⟩

theorem primary (T : Specialization π x (Cl K)) (global : B.IsFunField F K) (nz : x D ≠ 0)
    (wild : M.TameCurves D t π j) {g : GK K} (hg : g ∈ (places F K).inertia v)
    (a : Primary t g) : j (T.map g) = 1 := by
  obtain ⟨b,m,q⟩ := inertia T global nz hg
  rw [← q]
  exact wild b m (q.symm ▸ a.map T.map T.cont)

theorem closed_inertia (w : ClosureValuationSubring K) :
    IsClosed (InertiaGroupAt w : Set (GK K)) := by
  convert InertiaClosedness.isClosed_inert (K := K) w using 1
  exact Set.ext fun _ => mem_inertiaGroupAt_iff

omit [Finite F] in
theorem lift_inertia [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] {f : GK K →* A} (hp : t.Prime) (c : Continuous f)
    {g : GK K} (hg : g ∈ (places F K).inertia v) (a : Primary t (f g)) :
    ∃ y ∈ (places F K).inertia v, Primary t y ∧ f y = f g := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨w,e,hg⟩ := hg
  obtain ⟨y,m,b,q⟩ := a.lift_in hp c (closed_inertia w) (mem_inertiaGroupAt_iff.mpr hg)
  exact ⟨y,⟨w,e,mem_inertiaGroupAt_iff.mp m⟩,b,q⟩

omit [Finite F] in
theorem tame_quotient (hp : t.Prime) (N : OpenNormalSubgroup (GK K))
    (wild : ∀ v, ∀ g ∈ (places F K).inertia v, Primary t g → g ∈ N) :
    ∃ r : ℕ, ¬t ∣ r ∧ ∀ v, ∀ g ∈ (places F K).inertia v, g ^ r ∈ N := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨a,r,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := GK K ⧸ N.toSubgroup)).ne' t hp.ne_one
  refine ⟨r,o,?_⟩
  rintro v g ⟨w,m,h⟩
  apply (QuotientGroup.eq_one_iff _).mp
  exact Primary.bound (s := QuotientGroup.mk' N.toSubgroup) hp QuotientGroup.continuous_mk e
    (closed_inertia w) (mem_inertiaGroupAt_iff.mpr h) (fun y hy u =>
      (QuotientGroup.eq_one_iff _).mpr (wild v y ⟨w,m,mem_inertiaGroupAt_iff.mp hy⟩ u))

end CurveMap

open Lean in
run_cmd do
  for name in [``controlled_tame, ``CurveMap.primary, ``CurveMap.lift_inertia,
      ``CurveMap.tame_quotient] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
