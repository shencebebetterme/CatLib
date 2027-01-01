/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:24:43 +08:00
-/
import integrations.gln.CurveInertiaTests
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameLevels
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedLimits

/-! # A uniform prime-to-p exponent on every finite tame quotient
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension Specialization Specialization.Images
variable {J k : Type} [Field k] [Finite k] [Finite J]
    {M : NormalExtension (MvPolynomial J k)}
    {D : MvPolynomial J k} {C : Constants M k} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem tame_exponent (X : OpenChart C D) (b : ∃ n : ℕ+, Nonempty (Point D p n))
    (N : OpenNormalSubgroup (X.tameGroup p)) :
    ∃ r : ℕ, 0 < r ∧ ¬p ∣ r ∧
      ∀ x ∈ X.loops ⊤, Images.project N (X.tameMap p x) ^ r = 1 := by
  obtain ⟨a,r,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := Images.Part N)).ne' p (Fact.out : p.Prime).ne_one
  refine ⟨r,Nat.pos_of_ne_zero (fun k => o (k ▸ dvd_zero p)),o,?_⟩
  rintro x ⟨u,hu,_,ex⟩
  obtain ⟨T,v,g,⟨w,hw,hg⟩,eq⟩ := CurveMap.test X.unramified X.onto b X.cont hu
  have : CompactSpace (GK T.field) := absoluteGaloisCompact_holds T.field
  let I := ((InertiaGroupAt w).map T.map).comap X.i
  have cl : IsClosed (I : Set X.B) :=
    (((CurveMap.closed_inertia w).isCompact.image T.cont).isClosed).preimage X.inclusion.continuous
  have h : x ∈ I := ⟨g,mem_inertiaGroupAt_iff.mpr hg,eq.symm.trans ex⟩
  have sub : (I : Set X.B) ⊆ X.loops ⊤ := by
    rintro y ⟨z,hz,l⟩
    obtain ⟨t,ht,j⟩ := T.inertia v z ⟨w,hw,mem_inertiaGroupAt_iff.mp hz⟩
    exact ⟨t,ht,Subgroup.mem_top _,j.trans l⟩
  let f := (Images.project N).comp (X.tameMap p)
  have c : Continuous f := QuotientGroup.continuous_mk.comp (X.tame_continuous p)
  change f x ^ r = 1
  rw [← map_pow]
  exact Primary.bound Fact.out c e cl h fun y m z => by
    rw [MonoidHom.comp_apply,OpenChart.tame_kill (sub m) z,map_one]

open Lean in
run_cmd do
  for name in [``tame_exponent] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
