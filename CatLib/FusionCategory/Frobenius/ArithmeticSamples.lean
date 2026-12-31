/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:13:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticChamber
public import CatLib.FusionCategory.Frobenius.SimultaneousPotentials

/-! # One four-point section for all prepared systems at a place -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

open Hodge.Weighted
variable [FiniteDimensional ℂ V]

theorem Prepared.compatible {τ : Representation ℂ (Ordered r n) V}
    (h : Prepared κ τ) (a : WeightedOrdered r n) (hr : 0 < r) :
    ∃ S f, Compatible S f τ := by
  obtain ⟨S,f,u⟩ := simultaneous a hr (fun _ : Unit => τ) (fun _ => h)
  exact ⟨S,f,u ()⟩

theorem solve_samples {ι : Type} [Finite ι] (a : WeightedOrdered r 5) (hr : 0 < r)
    (d : ι → Sample r V) (h : ∀ i, Prepared κ (d i).ρ) :
    ∃ μ : Weighted.Weights (Ordered r 4), ∀ i, (d i).Solves μ := by
  obtain ⟨f,o,c⟩ := simultaneous_choice a hr _ h
  refine ⟨o.μ,fun i => ⟨o.system.start _ (d i).semi _,o.system.norm _ (d i).semi _,?_⟩⟩
  obtain ⟨s,g⟩ := (Hodge.compatible_iff _ _ _).mp (c i).chamber
  obtain ⟨u,v⟩ := g (d i).b
  exact ⟨u,(primitives o.system s).mp v⟩

/-- No bound on the number of systems, the size of a finite image or
the open subgroups supporting the transports is needed. -/
theorem all_samples (a : WeightedOrdered r 5) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ μ : Weighted.Weights (Ordered r 4), ∀ d : Sample r V, Prepared κ d.ρ → d.Solves μ := by
  let I := {d : Sample r V // Prepared κ d.ρ}
  have h : ∃ μ : Weighted.Weights (Ordered r 4), ∀ i : I, i.val.Solves μ := by
    simp only [Sample.solves_iff]
    apply simultaneous_mod (fun i : I => i.val.column) (fun _ => Sample.rhs V)
      (fun i => i.val.residual)
    intro s
    obtain ⟨μ,t⟩ := solve_samples a hr (fun i : s => i.val.val) (fun i => i.val.property)
    exact ⟨μ,fun i m => (i.val.solves_iff _).mp (t ⟨i,m⟩)⟩
  obtain ⟨μ,t⟩ := h
  exact ⟨μ,fun d m => t ⟨d,m⟩⟩

theorem shared_chamber (a : WeightedOrdered r 5) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V,
      Prepared κ ρ → Hodge.Compatible S ρ Five.chart := by
  by_cases m : ∃ ρ : Representation ℂ (Ordered r 5) V, Prepared κ ρ
  · obtain ⟨ρ,t⟩ := m
    obtain ⟨_,_,j⟩ := t.compatible a hr
    obtain ⟨μ,h⟩ := all_samples a hr κ V
    have k : Weighted.System μ V :=
      ⟨fun σ s b => (h ⟨ρ,j.semi,0,σ,s,b,0⟩ t).start,
        fun σ s z => (h ⟨ρ,j.semi,0,σ,s,0,z⟩ t).norm⟩
    refine ⟨k.forms,fun τ w => ?_⟩
    obtain ⟨_,_,y⟩ := w.compatible a hr
    obtain ⟨s,_⟩ := (Hodge.compatible_iff _ _ _).mp y.chamber
    refine (Hodge.compatible_iff _ _ _).mpr ⟨s,fun b => ?_⟩
    let e := Polygon.side0
    obtain ⟨u,v⟩ := (h ⟨τ,y.semi,b,τ.comp (Five.chart.edge r e),s e,0,0⟩ w).corners
    exact ⟨u,(primitives k s).mpr v⟩
  obtain ⟨o⟩ := Primitive.choose κ 1 V hr
  exact ⟨o.system.forms,fun ρ h => (m ⟨ρ,h⟩).elim⟩

/-- The exact `SimpleTests` conclusion, simultaneously for every system
admitting near-identity transport at one fixed place. -/
theorem prepared_pentagon (a : WeightedOrdered r 5) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V, Prepared κ ρ →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h := by
  obtain ⟨S,h⟩ := shared_chamber a hr κ V
  refine ⟨S,fun ρ t => ?_⟩
  obtain ⟨_,_,w⟩ := t.compatible a hr
  exact (compatible_iff_simple S ρ _ hr w.semi).mp (h ρ t)

end Association

end CatLib.Frobenius.Growth
