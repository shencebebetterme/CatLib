/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:27:13 +08:00
-/
import integrations.gln.UniformCohomology
import integrations.gln.CyclotomicCusp
import CatLib.FusionCategory.Frobenius.Deformation.TraceTower
import Lean.Util.CollectAxioms

/-! # Arithmetic actions at all lengths

The conditional statements use either geometric finiteness on the
three-punctured line or algebraicity of geometric traces for certain
simple systems in rank at least three, in positive characteristic.
The GLN actions and their compatibility are unconditional.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Hodge Growth Growth.Association Deformation
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

open Bands PadicSections PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

open External.Companion External.Companion.Weights in
theorem Tripod.Realized.finite {ℓ p : ℕ} {m : ProfiniteInt₃} {f : F2}
    (r : Tripod.Realized p m f) (hp : p.Prime) (fin : LineFiniteness ℓ p) :
    FixedFinite ℓ p (act m f).toMonoidHom := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,π,k,_,_,_,F,_,_,e,⟨x⟩⟩ := r
  exact fixed_of_comparison (primeToMap_comparison (P := F2) hp) (σ := F)
    (fun g => (e g).symm) (fin.fixed x)

open PadicSections.GrothendieckTeichmullerTheory.K in
theorem arithmetic_tower (r : ℕ) (hr : 0 < r) : TowerFor r EitherInput := by
  choose D w using Bands.chart r
  let T : ∀ n : ℕ, 0 < n → Pencil.Chart Growth.first (GroupOf r n)
    | 0,h => False.elim (by omega)
    | n+1,_ => D n
  refine ⟨T,?_⟩
  intro ℓ _ κ p hp ne U o a
  obtain ⟨m,f,u,bm,b,s,⟨L,c⟩,e⟩ := Tripod.near_cusps hp o a r hr
  have v (k : ℕ) (hk : 0 < k) :
      ∃ n y, Tripod.Realized p n y ∧ Pencil.power (act m f).toMonoidHom k =
        (act n y).toMonoidHom := by
    obtain ⟨n,y,ry,l⟩ := e k hk
    exact ⟨n,y,ry,MonoidHom.ext fun g => (Pencil.power_iterate _ _ _).trans (l g).symm⟩
  refine ⟨f,b,(act m f).toMonoidHom,u.bij.2,?_,?_⟩
  · rintro (fin|t)
    · intro k hk
      obtain ⟨n,y,ry,l⟩ := v k hk
      exact (congrArg (FixedFinite ℓ p) l).mpr (ry.finite hp fin)
    apply t.fixed_pair hp u.bij.2 L c
    intro k hk
    obtain ⟨n,y,ry,l⟩ := v k hk
    exact (congrArg (fun α => Nonempty (ArithmeticLine p α)) l).mpr ry.line
  rintro (_|n) hn
  · omega
  obtain ⟨σ,onto,c,t⟩ := w n u bm
  refine ⟨σ,⟨ordered_coherent _ _ (Tripod.five u),Bands.reversal u,s.word hp ne hr bm,
    onto,c,(act m f).toMonoidHom,u.bij.2,t,?_⟩,t⟩
  intro k hk
  obtain ⟨j,y,ry,l⟩ := v k hk
  exact (congrArg (Pencil.Chart.Test κ p fx) l).mpr (ry.test hp ne)

theorem testing_tower (r : ℕ) (hr : 0 < r) : TestTower r :=
  (arithmetic_tower r hr).three_point

open External

variable {r : ℕ}

theorem all_lengths_of_three_point (d : ThreePointFiniteness) (hr : 0 < r) : AllLengths r :=
  (testing_tower r hr).all d

theorem pentagon_tests_of_three_point (d : ThreePointFiniteness) (hr : 0 < r) :
    PentagonTests r :=
  (all_lengths_of_three_point d hr 5 le_rfl).pentagon hr

theorem remaining_boundary_of_three_point (d : ThreePointFiniteness) (hr : 0 < r)
    (n : ℕ) : RemainingBoundary n r :=
  remaining_boundary (fun m h _ => all_lengths_of_three_point d hr m (by omega)) hr

theorem universal_sections_of_three_point (d : ThreePointFiniteness) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A : Representation ℂ (Ordered r n) V), A.IsSemisimpleRepresentation → Chambers μ A :=
  (all_lengths_of_three_point d hr).sections hr

theorem ordered_of_three_point (d : ThreePointFiniteness) : OrderedForms ∧ OrderedBoundary :=
  Deformation.ordered_of_three_point testing_tower d

theorem all_lengths_of_simple_traces (d : SimpleTraces) (hr : 0 < r) : AllLengths r :=
  (arithmetic_tower r hr).traces d

theorem pentagon_tests_of_simple_traces (d : SimpleTraces) (hr : 0 < r) :
    PentagonTests r :=
  (all_lengths_of_simple_traces d hr 5 le_rfl).pentagon hr

theorem remaining_boundary_of_simple_traces (d : SimpleTraces) (hr : 0 < r)
    (n : ℕ) : RemainingBoundary n r :=
  remaining_boundary (fun m h _ => all_lengths_of_simple_traces d hr m (by omega)) hr

theorem universal_sections_of_simple_traces (d : SimpleTraces) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A : Representation ℂ (Ordered r n) V), A.IsSemisimpleRepresentation → Chambers μ A :=
  (all_lengths_of_simple_traces d hr).sections hr

theorem ordered_of_simple_traces (d : SimpleTraces) : OrderedForms ∧ OrderedBoundary :=
  ⟨fun _ hr => (all_lengths_of_simple_traces d hr).forms hr,
    fun n _ hr => (all_lengths_of_simple_traces d hr).boundary hr n⟩

open Lean in
run_cmd do
  for name in [``Gln.Tripod.Realized.finite, ``Gln.testing_tower, ``Gln.all_lengths_of_three_point,
      ``Gln.pentagon_tests_of_three_point, ``Gln.remaining_boundary_of_three_point, ``Gln.universal_sections_of_three_point,
      ``Gln.ordered_of_three_point, ``Gln.arithmetic_tower, ``Gln.all_lengths_of_simple_traces,
      ``Gln.pentagon_tests_of_simple_traces, ``Gln.remaining_boundary_of_simple_traces, ``Gln.universal_sections_of_simple_traces,
      ``Gln.ordered_of_simple_traces] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
