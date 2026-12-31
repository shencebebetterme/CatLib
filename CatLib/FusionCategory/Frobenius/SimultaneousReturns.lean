/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:58:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidSummands

/-! # Choosing the coefficient place and action for a finite family -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

open Filter Topology
variable [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]
    {A : ι → Representation ℂ (Ordered r n) V}

/-- One coefficient field and bounded generators for the whole list.
The representations need not be defined over a number field. -/
theorem common_bounded [Group.FG G] (a : ι → Representation ℂ G V) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      ∀ i, PlaceBounded κ.toRingHom (a i) := by
  choose S m h using fun i => generator_test (a i)
  obtain ⟨ℓ,e,κ,l⟩ := BoundedPlace.finite _ (Set.finite_iUnion m)
  exact ⟨ℓ,e,κ,fun i => h i ℓ κ fun x u => l x (Set.mem_iUnion.mpr ⟨i,u⟩)⟩

/-- At a given place we can use existing near-identity transports
or preserve the simple summands by passing to a power. -/
theorem simultaneous_returns (a : WeightedOrdered r n)
    (h : ∀ i, Transportable κ (A i) ∨
      (PlaceBounded κ.toRingHom (A i) ∧ (A i).IsSemisimpleRepresentation ∧ RigidSummands (A i))) :
    ∃ (p : ℕ) (D : Pencil.Chart first (GroupOf r n)) (f : FreePair)
      (σ : GroupOf r n →ₜ* GroupOf r n), Testing κ p r n D f σ ∧ D.GoodPrime p ∧ ℓ ≠ p ∧
        ∀ i, PeriodicAt κ p σ (A i) := by
  have := ordered_fg r n
  have m (i) : ∃ ρ : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom ρ ∧
      discrete ρ = A i ∧ ∀ᶠ f in 𝓝 (1 : FreePair),
        ∀ p D σ, Testing κ p r n D f σ → Returns σ ρ := by
    rcases h i with ⟨ρ,c,y,u⟩|⟨b,s,w⟩
    · refine ⟨ρ,c,y,?_⟩
      filter_upwards [u] with f l
      intro p D σ t
      obtain ⟨U,k⟩ := l t.coherent.pentagon
      exact ⟨1,Nat.one_pos,U,k.unit,fun g => by rw [iterate_one]; exact k.transport t c g⟩
    obtain ⟨ρ,c,y⟩ := extend_bounded κ (A i) b
    rw [← y] at s w
    exact ⟨ρ,c,y,Eventually.of_forall fun _ _ _ _ t => w.returns s c t.onto⟩
  choose R l e j using m
  obtain ⟨D,test⟩ := a
  have av : ∀ᶠ p : ℕ in atTop, ∀ i, p.Prime → Avoids κ p (R i) :=
    eventually_all.mpr fun i => eventually_avoids (l i)
  obtain ⟨N,bound⟩ := eventually_atTop.mp av
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (eventually_all.mpr j)
  obtain ⟨f,y,σ,t⟩ := test ℓ κ p q (by omega) W op one
  exact ⟨p,D,f,σ,t,⟨q,by omega⟩,by omega,fun i =>
    ⟨R i,l i,e i,bound p (by omega) i q,sub y i p D σ t⟩⟩

open Hodge.Weighted

theorem periodic_family (a : WeightedOrdered r n)
    (m : ∀ i, (Set.range (A i)).Finite ∨
      ((A i).IsSemisimpleRepresentation ∧ RigidSummands (A i))) :
    PeriodicComparison (bundle A) := by
  have := ordered_fg r n
  obtain ⟨ℓ,v,κ,h⟩ := common_bounded A
  have b (i) : Transportable κ (A i) ∨
      (PlaceBounded κ.toRingHom (A i) ∧ (A i).IsSemisimpleRepresentation ∧ RigidSummands (A i)) := by
    rcases m i with m|m
    · obtain ⟨R,c,e,_,w⟩ := finite_prepared κ (A i) m
      exact .inl ⟨R,c,e,w⟩
    exact .inr ⟨h i,m⟩
  obtain ⟨p,D,f,σ,t,q,ne,u⟩ := simultaneous_returns a b
  exact ⟨ℓ,v,κ,p,D,f,σ,t,q,ne,PeriodicAt.bundle u⟩

end Association

end CatLib.Frobenius.Growth
