/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:19:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InteriorChamber
public import CatLib.FusionCategory.Frobenius.UniformPrimitives
public import CatLib.FusionCategory.Frobenius.PeriodicTests

/-! # A single system of potentials for the full collection of periodic coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

open External Boundary
variable {μ : Hodge.Weighted.Weights (Ordered r 4)} [FiniteDimensional ℂ V]

namespace Orbit
variable {ι : Type} [Fintype ι] {A : ι → Representation ℂ (Ordered r n) V}

theorem project_view (u : Hodge.Weighted.System μ (ι → V)) (w : Hodge.Weighted.System μ V)
    {b : ∀ i, cocycles₁ (Rep.of (A i))} {x y : Ordered r n} {d : ι → V}
    (v : View u.forms (bundle A) (together A b) x y d) (i : ι) :
    View w.forms (A i) (b i) x y (d i) := by
  obtain ⟨l,rfl,rfl,s,a⟩ := v
  have j := semi_component (R := fun k => (A k).comp l) s i
  refine ⟨l,rfl,rfl,j,?_⟩
  rw [Hodge.Weighted.period] at a ⊢
  have e := congrArg (LinearMap.proj (R := ℂ) (φ := fun _ : ι => V) i) a
  rw [map_sub,lift_map,lift_map] at e
  exact e

theorem project_compatible (u : Hodge.Weighted.System μ (ι → V)) (w : Hodge.Weighted.System μ V)
    (h : Association.Compatible u.forms f (bundle A)) (i : ι) :
    Association.Compatible w.forms f (A i) := by
  refine ⟨semi_component h.semi i,h.coherent,fun q => ?_⟩
  let b : ∀ j, cocycles₁ (Rep.of (A j)) := Pi.single i q
  have e : b i = q := Pi.single_eq_same _ _
  obtain ⟨v,t⟩ := h.lifts (together A b)
  refine ⟨fun x => v x i,⟨?_,?_⟩⟩
  · intro g a c m ac cn v₀
    rw [← e]
    exact congrFun (t.fixed m ac cn v₀) i
  intro a c d k g l t₀ y
  rw [← e]
  exact project_view u w (t.along t₀ y) i

end Orbit

theorem Testing.periodic_potential (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (m : Coordinates.Uniform κ (Primitive.forward f) μ)
    (s : τ.IsSemisimpleRepresentation) (h : PeriodicAt κ p σ τ) :
    Association.Compatible (m.system hr V).forms f τ := by
  obtain ⟨ρ,c,rfl,av,_|k,hk,U,u,e⟩ := h
  · omega
  have a := t.cycle hr q ne c av ((discrete_ss c).mpr s) u e (m.choice hr (Fin (k+1) → V))
  exact Orbit.project_compatible (m.system hr _) (m.system hr _) a 0

theorem PeriodicComparison.potential (h : PeriodicComparison τ) (hr : 0 < r)
    (s : τ.IsSemisimpleRepresentation) :
    ∃ S f, Association.Compatible S f τ := by
  obtain ⟨_,_,κ,_,_,f,_,t,q,ne,b⟩ := h
  obtain ⟨μ,m⟩ := Coordinates.all_ranks hr κ (Primitive.forward f)
  exact ⟨_,_,t.periodic_potential hr q ne m s b⟩

end Association

end CatLib.Frobenius.Growth
