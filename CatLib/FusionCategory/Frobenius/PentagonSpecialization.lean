/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:40:13 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PentagonOperators
public import CatLib.FusionCategory.Frobenius.AperiodicTests

/-! # Transferring the pentagon equations from finite images
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Association.Move
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open groupCohomology Sphere Hodge Hodge.Weighted
variable {r n : ℕ} (Q : Packets n) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r n) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}

open External


namespace Table

local instance : Fintype Side := Fintype.ofFinite _

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {R : Point κ → Representation ℂ (Ordered r n) V} {S : Set (Ordered r n)}


theorem varies_diff (h : VariesAction R) (g : Ordered r n) {u : Point κ → V}
    (a : Varies u) : Varies (fun φ => diff (R φ) (u φ) g) :=
  (Varies.linear (f := fun φ => R φ g) (h g) a).sub a

theorem varies_equations (a : Reader R S) (h : VariesAction R) (i) (v) : Varies (fun φ => equations a φ i v) :=
  (a.varies (i.1*i.2) v.1).sub
    ((Varies.linear (f := fun φ => R φ i.1) (h i.1) (a.varies i.2 v.1)).add
      (a.varies i.1 v.1))

theorem varies_coeff (a : Reader R S) (h : VariesAction R) (g : Ordered r 4)
    (x : Input S V) : Varies (fun φ => coefficient Q a φ g x) := by
  refine Varies.pi fun i => ?_
  rcases i with f|i
  · exact (Varies.const (0 : V)).prod ((Varies.const (0 : V)).prod
      ((a.varies (onSide Q r f g) x.1).sub (a.varies (onSide Q r f (Four.turnPair r g)) x.1)))
  let w := route Q r i
  have d := varies_diff h (w g) (Varies.const x.2)
  exact (varies_diff h (w (Four.zero r)) (a.varies (w g) x.1)).prod
    ((varies_diff h (w (Four.zero r)) d).prod (varies_diff h (w (Four.one r)) d))

theorem varies_target (a : Reader R S) (h : VariesAction R) (v : Input S V) :
    Varies (fun φ => rhs Q a φ v) := by
  refine Varies.pi fun i => ?_
  rcases i with f|i
  · exact (a.varies (leftLoop Q r f) v.1).prod ((a.varies (rightLoop Q r f) v.1).prod (Varies.const (0:V)))
  let w := route Q r i
  exact (a.varies (w (Four.zero r)) v.1).prod
    ((varies_diff h (w (Four.zero r)) (Varies.const v.2)).prod
      (varies_diff h (w (Four.one r)) (Varies.const v.2)))

theorem varies_vertices (h : VariesAction R) (u : Flag → V) :
    Varies (fun φ => vertices Q (R φ) u) := by
  refine Varies.pi fun i => ?_
  rcases i with f|i
  · exact (varies_diff h (leftLoop Q r f) (Varies.const (u (Weighted.first f)))).prod
      ((varies_diff h (rightLoop Q r f) (Varies.const (u (last f)))).prod
        (Varies.const (u (last f) - u (Weighted.first f))))
  exact Varies.const (0 : V × V × V)

open External.Companion External.Companion.Weights Association

theorem transfer (h : VariesAction R) :
    ∃ m χ, (∃ μ, FaceConditions Q μ (R (atTime κ m))) ↔
      ∃ μ, FaceConditions Q μ (R (atRoots κ χ)) := by
  have := ordered_fg r n
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp this)
  have := fin.to_subtype
  obtain ⟨a⟩ := exists_reader h gen
  obtain ⟨m,χ,w⟩ := feasible_transfer (equations a) (fun φ => vertices Q (R φ))
    (coefficient Q a) (rhs Q a) (varies_equations a h) (varies_vertices Q h) (varies_coeff Q a h) (varies_target Q a h)
  exact ⟨m,χ,by rw [← feasible Q a,← feasible Q a]; exact w⟩

section
variable {ρ : Representation ℂ (Ordered r 5) V}
  {R : Point κ → Representation ℂ (Ordered r 5) V}

theorem finite (w : WeightedOrdered r 5) (hr : 0 < r)
    (h : (range ρ).Finite) : ∃ μ, FaceConditions Five.chart μ ρ := by
  have a : PeriodicComparison ρ := by
    by_contra k
    exact PeriodicComparison.infinite w k h
  have s := RepresentationTheory.semisimple_of_finite_image ρ h
  obtain ⟨e,μ,m⟩ := a.five hr s
  have b : Hodge.Weighted.System μ V :=
    ⟨fun π t c => (m ⟨ρ,s,0,π,t,c,0⟩ rfl).start,
      fun π t z => (m ⟨ρ,s,0,π,t,0,z⟩ rfl).norm⟩
  let i := Polygon.side0
  exact ⟨μ,conditions b e fun c =>
    (m ⟨ρ,s,c,ρ.comp (Five.chart.edge r i),e i,0,0⟩ rfl).corners⟩

theorem torsion (w : WeightedOrdered r 5) (hr : 0 < r) (h : VariesAction R)
    (t : ∀ χ, (range (R (atRoots κ χ))).Finite) :
    ∃ m μ, FaceConditions Five.chart μ (R (atTime κ m)) := by
  obtain ⟨m,χ,e⟩ := transfer Five.chart h
  exact ⟨m,e.mpr (finite w hr (t χ))⟩

end
end Table

end CatLib.Frobenius.Growth.Torus
