/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:35:48 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.CorrectedSections
public import CatLib.FusionCategory.Frobenius.FiveFailure

/-! # Local tests for a common pentagon weight

Only the restrictions of the five-point cocycles and the coboundaries
of the corresponding edge actions enter the local tests. Both orientations
use the same scalar weight.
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


abbrev Direction := Side × Bool

def route (r : ℕ) (i : Direction) := (side r i.1).comp (orient r i.2)

def endpoint (r : ℕ) : Bool → Ordered r 4
  | false => Four.zero r
  | true => Four.one r

omit [FiniteDimensional ℂ V] in
theorem extend_endpoints {w z : V}
    (h : ∀ j, diff σ w (endpoint r j) = diff σ z (endpoint r j)) :
    diff σ w = diff σ z := by
  have le : ⊤ ≤ TwistQuotient.fixesNegative (coboundary σ z) w := by
    rw [← Four.generate,Subgroup.closure_le]
    rintro _ (rfl|rfl|e)
    · exact h false
    · exact h true
    exact e.elim
  exact funext fun g => le (Subgroup.mem_top g)

omit [FiniteDimensional ℂ V] in
theorem route_ss (e : EdgeSemisimple ρ Five.chart) (i : Direction) :
    Representation.IsSemisimpleRepresentation (ρ.comp (route r i)) := by
  rcases i with ⟨j,_|_⟩
  · exact e j.2
  exact Four.ss_reverse (fun _ : Unit => ρ.comp (side r j)) () (e j.2)

structure FaceConditions (μ : Hodge.Weighted.Weights (Ordered r 4))
    (ρ : Representation ℂ (Ordered r 5) V) : Prop where
  start : ∀ (b : cocycles₁ (Rep.of ρ)) (i : Direction),
    diff ρ (lift μ (fun g => b (route r i g))) (route r i (Four.zero r)) =
      b (route r i (Four.zero r))
  solve : ∀ (z : V) (i : Direction) (j : Bool),
    let τ := ρ.comp (route r i)
    diff τ (lift μ (diff τ z)) (endpoint r j) = diff τ z (endpoint r j)
  corners : ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Corners μ ρ b u

theorem FaceConditions.adjust (hr : 0 < r) (h : Hodge.Weighted.System ν V)
    (e : EdgeSemisimple ρ Five.chart) (k : FaceConditions μ ρ) :
    Hodge.Weighted.System (Correction.adjust μ ν) V ∧
    ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Corners (Correction.adjust μ ν) ρ b u := by
  refine ⟨Correction.system h μ,fun b => ?_⟩
  obtain ⟨u,m⟩ := k.corners b
  have keep (i : Direction) :
      lift (Correction.adjust μ ν) (fun g => b (route r i g)) =
        lift μ (fun g => b (route r i g)) :=
    Correction.preserve hr h (route_ss e i) (Boundary.restrict b _) (k.start b i)
      (fun z => extend_endpoints (σ := ρ.comp (route r i)) (k.solve z i))
  refine ⟨u,fun f => ⟨(m f).1,(m f).2.1,?_⟩⟩
  exact (m f).2.2.trans (congrArg₂ (· - ·) (keep (f,false)).symm (keep (f,true)).symm)

theorem conditions (h : Hodge.Weighted.System μ V)
    (e : EdgeSemisimple ρ Five.chart)
    (k : ∀ b : cocycles₁ (Rep.of ρ), ∃ u, Corners μ ρ b u) :
    FaceConditions μ ρ :=
  ⟨fun b i => h.start _ (route_ss e i) (Boundary.restrict b _),
    fun z i j => congrFun (h.norm _ (route_ss e i) z).solve (endpoint r j),k⟩


open External.Companion External.Companion.Weights Association

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

theorem FaceConditions.at_place (κ : ℂ ≃+* PadicAlgCl ℓ) (hr : 0 < r)
    (e : EdgeSemisimple ρ Five.chart) (k : FaceConditions μ ρ) :
    Move.AtPlace κ ρ := by
  obtain ⟨ν,w⟩ := Growth.Coordinates.all_ranks hr κ id
  obtain ⟨v,u⟩ := k.adjust hr (w.system hr V) e
  exact ⟨e,_,Move.basic_of_system κ v,u⟩

theorem at_place_iff (hr : 0 < r) (h : PlaceBounded κ.toRingHom ρ) :
    Move.AtPlace κ ρ ↔ EdgeSemisimple ρ Five.chart ∧
      ∃ μ : Hodge.Weighted.Weights (Ordered r 4), FaceConditions μ ρ := by
  have := ordered_fg r 4
  refine ⟨?_,fun ⟨e,_,k⟩ => k.at_place κ hr e⟩
  rintro ⟨e,μ,a,f⟩
  have sol (τ : Representation ℂ (Ordered r 4) V) (s : τ.IsSemisimpleRepresentation)
      (l : PlaceBounded κ.toRingHom τ) :
      (∀ b : cocycles₁ (Rep.of τ), diff τ (lift μ b.val) (Four.zero r) = b (Four.zero r)) ∧
      ∀ z, Normalized μ τ z := by
    obtain ⟨π,c,rfl⟩ := extend_bounded κ τ l
    have m := (discrete_ss c).mpr s
    refine ⟨fun b => ?_,a.normal c m⟩
    obtain ⟨B,k,y⟩ := extend_cocycle c b
    rw [show b = Boundary.restrict B (External.Companion.incl _) from Subtype.ext (funext y).symm]
    exact a.start π c m B k
  have j (i) := sol _ (route_ss e i) (h.comp (route r i))
  exact ⟨e,μ,fun b i => (j i).1 (Boundary.restrict b _),
    fun z i k => congrFun ((j i).2 z).solve (endpoint r k),f⟩
end CatLib.Frobenius.Growth.Torus
