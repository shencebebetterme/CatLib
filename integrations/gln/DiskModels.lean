/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:21:58 +08:00
-/
import integrations.gln.PrimitiveCollision
import CatLib.FusionCategory.Frobenius.MarkedInertia.IntegralLines
import integrations.gln.TameMarkings

/-! # The compact inertia model of every prescribed disk twist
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
open Polynomial
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p : ℕ} {w : Fin n → I} {k K : Type}
    [Field k] [Finite k] [Field K] [Algebra (AlgebraicClosure k) K] [IsAlgClosed K]
    [Fact p.Prime] [CharP k p]
    (M : Detectors.Frame (colorConstants w k) K) (Y : RootFrame (colorExtension w k))

local notation "𝕜" => AlgebraicClosure k

omit [Fact p.Prime] [CharP k p] in
theorem label_coordinates {f : Fin n → k[X]}
    (T : NormalExtension.Specialization (labelChart Y).π (Line.parameter f) (Cl (RatFunc k))) :
    pointOver T ∘ Y.root = Line.poly k ∘ f := by
  funext i
  rw [comp_apply,point_coordinate,Line.parameter,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  rfl

theorem turn_model (hn : (n:𝕜) ≠ 0) (large : n < p) : TurnModel M Y hn p := by
  have : CharP (Cl (RatFunc k)) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc k) _).injective p
  have : CompactSpace (GK (RatFunc k)) := absoluteGaloisCompact_holds _
  have hn' : (n:k) ≠ 0 := fun e => hn (by
    rw [← map_natCast (algebraMap k 𝕜),e,map_zero])
  have global : CurveField (RatFunc k) :=
    ⟨k,inferInstance,inferInstance,inferInstance,ratFunc_isFunField k⟩
  obtain ⟨W,hw⟩ := RankOneTwistsMain.up1 (Line.origin k).val
  have h (t) (m : t ∈ InertiaGroupAt W) : PlaceInertia W t :=
    ⟨fun e => (Line.origin k).2.2 (hw.symm.trans e),
      (mem_inertiaGroupAt_iff.mp m).1,(mem_inertiaGroupAt_iff.mp m).2⟩
  intro s S e m i o
  have nz := disk_regular (k := k) w large s S
  obtain ⟨T⟩ := Line.realization (labelChart Y).cont nz (labelChart Y).unramified
  refine compact_model (M := M) (hn := hn) (d := diff e) T global (Line.param_nonzero nz)
    (InertiaGroupAt W) (CurveMap.closed_inertia W).isCompact h ?_ ?_ o
  · rw [label_coordinates]
    exact disk_scaled large hn' _ (Reads.small _ (Line.origin_small hw)) (Line.poly_nonzero X_ne_zero)
  rw [label_coordinates,← form_map,disk_difference m]
  apply Line.primitive_collision hw
  exact sub_ne_zero.mpr (fun t => e.2
    ((numbered_cluster (k := k) large s univ).inside (mem_univ _) (mem_univ _) t))

open Lean in
run_cmd do
  for name in [``label_coordinates, ``turn_model] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
