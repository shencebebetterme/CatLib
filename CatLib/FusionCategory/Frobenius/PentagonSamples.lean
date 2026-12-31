/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:51:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedIntervals
public import CatLib.FusionCategory.Frobenius.OrderedTests

/-! # The five corner equations for shared weights

A sample tests one five-point cocycle, one four-point cocycle and
one exact four-point cocycle. The latter two provide the linear
normalizations used by the path formula. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open External

/-- Both orientations are included. -/
abbrev Side := {e : Diagonal × Diagonal × Diagonal // Edge e.1 e.2.1 e.2.2}

def side (r : ℕ) (e : Side) := Five.chart.edge r e.2

def first (e : Side) : Flag := {e.val.1,e.val.2.1}

def last (e : Side) : Flag := {e.val.1,e.val.2.2}

def x (r : ℕ) (e : Side) := Five.chart.loopAt r e.val.2.1

def y (r : ℕ) (e : Side) := Five.chart.loopAt r e.val.2.2

theorem endpoints (r : ℕ) (e : Side) : side r e (Four.zero r) = x r e ∧
    side r e (Four.one r) = y r e := Five.chart.endpoints r e.2

structure Sample (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ρ : Representation ℂ (Ordered r 5) V
  ss : ρ.IsSemisimpleRepresentation
  b : cocycles₁ (Rep.of ρ)
  σ : Representation ℂ (Ordered r 4) V
  semi : σ.IsSemisimpleRepresentation
  c : cocycles₁ (Rep.of σ)
  z : V

def Corners (μ : Weights (Ordered r 4)) (ρ : Representation ℂ (Ordered r 5) V)
    (b : cocycles₁ (Rep.of ρ)) (u : Flag → V) : Prop :=
  ∀ e : Side, diff ρ (u (first e)) (x r e) = b (x r e) ∧
    diff ρ (u (last e)) (y r e) = b (y r e) ∧
    u (first e) - u (last e) = lift μ (fun g => b (side r e g)) -
      lift μ (fun g => b (side r e (Four.turnPair r g)))

structure Sample.Solves (d : Sample r V) (μ : Weights (Ordered r 4)) : Prop where
  start : diff d.σ (lift μ d.c.val) (Four.zero r) = d.c (Four.zero r)
  norm : Normalized μ d.σ d.z
  corners : ∃ u : Flag → V, Corners μ d.ρ d.b u

theorem system_of_samples {μ : Weights (Ordered r 4)}
    (h : ∀ d : Sample r V, d.Solves μ) : System μ V := by
  let ρ := Representation.trivial ℂ (Ordered r 5) V
  have s : ρ.IsSemisimpleRepresentation := by
    apply RepresentationTheory.semisimple_of_finite_image
    apply (Set.finite_singleton (1 : Module.End ℂ V)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  exact ⟨fun σ t c => (h ⟨ρ,s,0,σ,t,c,0⟩).start,fun σ t z => (h ⟨ρ,s,0,σ,t,0,z⟩).norm⟩

theorem primitives {μ : Weights (Ordered r 4)} (h : System μ V)
    {ρ : Representation ℂ (Ordered r 5) V} (e : EdgeSemisimple ρ Five.chart)
    {b : cocycles₁ (Rep.of ρ)} {u : Flag → V} :
    Primitives h.forms ρ Five.chart e b u ↔ Corners μ ρ b u := by
  constructor
  · intro w i
    obtain ⟨a,d,v⟩ := w i.property
    rw [period] at v
    exact ⟨a,d,v⟩
  intro w s i j f
  obtain ⟨a,d,v⟩ := w ⟨(s,i,j),f⟩
  rw [period]
  exact ⟨a,d,v⟩

def Edges (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Ordered r 5) V),
    ρ.IsSemisimpleRepresentation → EdgeSemisimple ρ Five.chart

theorem pentagon_of_samples (edge : Edges r)
    (solve : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      ∃ μ : Weights (Ordered r 4), ∀ d : Sample r V, d.Solves μ) : PentagonTests r := by
  intro V _ _ _
  obtain ⟨μ,h⟩ := solve V
  have t := system_of_samples h
  refine ⟨t.forms,fun ρ s => ⟨edge V ρ s,?_⟩⟩
  intro _ _ _ b _ _
  let i : Side := ⟨(Polygon.S₀,Polygon.P,Polygon.Q),Polygon.side0⟩
  have si : Representation.IsSemisimpleRepresentation (ρ.comp (side r i)) := edge V ρ s i.property
  obtain ⟨u,m⟩ := (h ⟨ρ,s,b,ρ.comp (side r i),si,0,0⟩).corners
  exact ⟨u,(primitives t (edge V ρ s)).mpr m⟩

end CatLib.Frobenius.Hodge.Weighted
