/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:48:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComponentTests

/-! # The cohomology tests for systems fixed by an iterate -/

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

open External

def PeriodicAt (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ) (σ : GroupOf r n →ₜ* GroupOf r n)
    (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ ρ : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom ρ ∧
    discrete ρ = τ ∧ Avoids κ p ρ ∧
    ∃ k : ℕ, 0 < k ∧ ∃ U : End ℂ V, IsUnit U ∧ ∀ g, U * ρ g = ρ (σ^[k] g) * U

/-- A comparison may be made at any place, for any good test and
after any positive number of iterations. -/
def PeriodicComparison (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ)
    (D : Pencil.Chart first (GroupOf r n)) (f : FreePair) (σ : GroupOf r n →ₜ* GroupOf r n),
    Testing κ p r n D f σ ∧ D.GoodPrime p ∧ ℓ ≠ p ∧ PeriodicAt κ p σ τ

variable [FiniteDimensional ℂ V]

theorem Transportable.periodic (a : WeightedOrdered r n) (h : Transportable κ τ) :
    PeriodicComparison τ := by
  obtain ⟨ρ,l,rfl,m⟩ := h
  obtain ⟨D,test⟩ := a
  obtain ⟨N,bound⟩ := Filter.eventually_atTop.mp (eventually_avoids l)
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp m
  obtain ⟨f,y,σ,t⟩ := test ℓ κ p q (by omega) W op one
  obtain ⟨U,k⟩ := sub y t.coherent.pentagon
  exact ⟨ℓ,‹_›,κ,p,D,f,σ,t,⟨q,by omega⟩,by omega,ρ,l,rfl,bound p (by omega) q,1,
    Nat.one_pos,U,k.unit,fun g => by rw [iterate_one]; exact k.transport t l g⟩

theorem Testing.cycle (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (av : Avoids κ p ρ) (s : ρ.IsSemisimpleRepresentation)
    (u : IsUnit U) (e : ∀ g, U * ρ g = ρ (σ^[k+1] g) * U)
    (o : Primitive.Choice κ f (Fin (k+1) → V) r) :
    Association.Compatible o.system.forms f
      (bundle fun i => discrete (Orbit.system σ ρ k i)) := by
  have l := Orbit.bundle_cont (Orbit.cont c σ k)
  have b : Avoids κ p (bundle (Orbit.system σ ρ k)) :=
    Orbit.bundle_avoids fun i => av.pull (Pencil.power σ.toMonoidHom i.val)
  have z := bundle_ss (Orbit.semi t.onto s k)
  have y := framed_of_transport t (Orbit.shift_unit u k) (Orbit.moves e)
  exact t.compatible hr q ne (t.controls l b (t.pairs l b z y)) y o

theorem PeriodicComparison.fan (h : PeriodicComparison τ) (hr : 0 < r)
    (s : τ.IsSemisimpleRepresentation) : FanDetection τ := by
  obtain ⟨ℓ,_,κ,p,D,f,σ,t,q,ne,ρ,c,rfl,av,_|k,hk,U,u,e⟩ := h
  · omega
  obtain ⟨o⟩ := Primitive.choose κ f (Fin (k+1) → V) hr
  exact Orbit.fan (t.cycle hr q ne c av ((discrete_ss c).mpr s) u e o).fan 0

variable {π : Representation ℂ (Ordered r 5) V}

theorem PeriodicComparison.five (h : PeriodicComparison π) (hr : 0 < r)
    (s : π.IsSemisimpleRepresentation) : EdgeSemisimple π Five.chart ∧
      ∃ μ : Weighted.Weights (Ordered r 4), ∀ d : Sample r V, d.ρ = π → d.Solves μ := by
  obtain ⟨ℓ,_,κ,p,D,f,σ,t,q,ne,ρ,c,rfl,av,_|k,hk,U,u,e⟩ := h
  · omega
  obtain ⟨o⟩ := Primitive.choose κ f (Fin (k+1) → V) hr
  have a := t.cycle hr q ne c av ((discrete_ss c).mpr s) u e o
  have z (i) := (discrete_ss (Orbit.cont c σ k i)).mp
    (Orbit.semi t.onto ((discrete_ss c).mpr s) k i)
  exact ⟨Orbit.edges ((Hodge.compatible_iff _ _ _).mp a.chamber).1 0,
    o.μ,Orbit.solves o a z 0⟩

end Association

end CatLib.Frobenius.Growth
