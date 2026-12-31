/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:25:34 +08:00
-/
import integrations.gln.PeriodicCohomology
import CatLib.FusionCategory.Frobenius.UniformDiagonal
import Lean.Util.CollectAxioms

/-! # A single four-point section across all ranks and lengths

Use the same Galois element on the charts for every positive length.
The scalar functional is chosen before the coefficient space, the
representation, the cuts and the cocycle.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Hodge Growth Growth.Association
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 980000

open Bands PadicSections PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K in
theorem uniform_ordered (r : ℕ) (hr : 0 < r) : UniformOrdered r := by
  choose D w using Bands.chart r
  let T : ∀ n : ℕ, 0 < n → Pencil.Chart Growth.first (GroupOf r n)
    | 0,h => False.elim (by omega)
    | n+1,_ => D n
  refine ⟨T,?_⟩
  intro ℓ _ κ p hp ne U o a
  obtain ⟨m,f,u,bm,b,s,e⟩ := Tripod.near_tested (κ := κ) hp ne o a r hr
  refine ⟨f,b,?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨σ,onto,c,t⟩ := w n u bm
  exact ⟨σ,ordered_coherent _ _ (Tripod.five u),Bands.reversal u,s.word hp ne hr bm,
    onto,c,(act m f).toMonoidHom,u.bij.2,t,e⟩

variable {r ℓ : ℕ} [Fact ℓ.Prime]

theorem recurrent_chambers (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
          RecurrentPlaces τ → Chambers μ τ :=
  (uniform_ordered r hr).recurrent hr

theorem chambers_at_place (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
          RecurrentAt κ τ → Chambers μ τ :=
  (uniform_ordered r hr).fixed_place hr κ

theorem uniform_sections (hr : 0 < r) :
    ∃ μ : Hodge.Weighted.Weights (Ordered r 4),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        ∃ h : Hodge.Weighted.System μ V, ∀ {n : ℕ}, 5 ≤ n →
          ∀ τ : Representation ℂ (Ordered r n) V,
            (Set.range τ).Finite ∨ (τ.IsSemisimpleRepresentation ∧ RigidSummands τ) →
              ∀ p : Packets n, Hodge.Compatible h.forms τ p :=
  (uniform_ordered r hr).sections hr

/-- One scalar functional at each twist level, chosen before the ribbon
category, the word, its marking and its coefficients. The very same
functional works for every semisimple system with the return property. -/
theorem uniform_diagonal :
    ∃ μ : SectionFamily, AllRecurrent μ ∧ DiagonalChambers μ :=
  Association.uniform_diagonal uniform_ordered

open Lean in
run_cmd do
  for name in [``Gln.uniform_ordered, ``Gln.recurrent_chambers, ``Gln.chambers_at_place,
      ``Gln.uniform_sections, ``Gln.uniform_diagonal] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
