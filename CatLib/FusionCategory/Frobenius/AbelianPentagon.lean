/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:42:39 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AlignedExpansion

/-! # Simultaneous pentagon tests for virtually abelian monodromy
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open groupCohomology Sphere Hodge Hodge.Weighted
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r 5) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}

open External


open External.Companion External.Companion.Weights Association

theorem VirtuallyAbelian.five (h : VirtuallyAbelian ρ) (s : ρ.IsSemisimpleRepresentation)
    (w : UniformOrdered r) (hr : 0 < r) :
    ∃ μ : Hodge.Weighted.Weights (Ordered r 4), Hodge.Weighted.System μ V ∧
      ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Corners μ ρ b u := by
  obtain ⟨ℓ,pr,κ,R,I,m,b,N,rfl,d⟩ := h.realize s
  have := QuotientGroup.discreteTopology N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have a := d.five (QuotientGroup.mk'_surjective _) s w hr
  obtain ⟨e,μ,k⟩ := (at_place_iff (ρ := discrete R) (κ := κ) hr
    (d.cont.bounded.comp (External.Companion.incl _))).mp a
  obtain ⟨ν,t⟩ := Growth.Coordinates.all_ranks hr κ id
  exact ⟨_,k.adjust hr (t.system hr V) e⟩

theorem VirtuallyAbelian.sample (w : UniformOrdered r) (hr : 0 < r)
    (d : Sample r V) (h : VirtuallyAbelian d.ρ) : d.InSpan := by
  obtain ⟨μ,v,c⟩ := h.five d.ss w hr
  exact d.inSpan_of_solves (μ := μ) ⟨v.start _ d.semi _,v.norm _ d.semi _,c d.b⟩

theorem VirtuallyAbelian.samples (w : UniformOrdered r) (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ μ : Hodge.Weighted.Weights (Ordered r 4),
      ∀ d : Sample r V, VirtuallyAbelian d.ρ → d.Solves μ := by
  let I := {d : Sample r V // VirtuallyAbelian d.ρ}
  have q : ∃ μ : Hodge.Weighted.Weights (Ordered r 4), ∀ i : I, i.val.Solves μ := by
    simp only [Sample.solves_iff]
    apply simultaneous_mod (fun i : I => i.val.column) (fun _ => Sample.rhs V)
      (fun i => i.val.residual)
    intro u
    let d := fun i : u => i.val.val
    have b : VirtuallyAbelian (batch d).ρ := bundled (A := fun i : u => i.val.val.ρ)
      (fun i : u => i.val.property)
    obtain ⟨a,m⟩ := (batch d).inSpan_iff.mp (sample w hr _ b)
    exact ⟨weight a,fun i t => (i.val.solves_iff _).mp (component d m ⟨i,t⟩)⟩
  obtain ⟨μ,h⟩ := q
  exact ⟨μ,fun d t => h ⟨d,t⟩⟩

/-- All representations satisfying the hypotheses share the same
four-point representatives, including when their images are infinite. -/
theorem VirtuallyAbelian.pentagon (w : UniformOrdered r) (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      π.IsSemisimpleRepresentation → VirtuallyAbelian π →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h := by
  obtain ⟨μ,t⟩ := samples w hr V
  let A := Representation.trivial ℂ (Ordered r 5) V
  have s : A.IsSemisimpleRepresentation := by
    apply RepresentationTheory.semisimple_of_finite_image
    apply (Set.finite_singleton (1 : End ℂ V)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  have l : Hodge.Weighted.System μ V :=
    ⟨fun τ e b => (t ⟨A,s,0,τ,e,b,0⟩ (VirtuallyAbelian.trivial _ _)).start,
      fun τ e z => (t ⟨A,s,0,τ,e,0,z⟩ (VirtuallyAbelian.trivial _ _)).norm⟩
  refine ⟨l.forms,fun τ v p => (compatible_iff_simple _ τ _ hr v).mp ?_⟩
  have j : EdgeSemisimple τ Five.chart := fun e => p.restriction v (Five.chart.edge r e)
  refine (Hodge.compatible_iff _ _ _).mpr ⟨j,fun b => ?_⟩
  let i := Polygon.side0
  obtain ⟨u,a⟩ := (t ⟨τ,v,b,τ.comp (Five.chart.edge r i),j i,0,0⟩ p).corners
  exact ⟨u,(primitives l j).mpr a⟩

end CatLib.Frobenius.Growth.Torus
