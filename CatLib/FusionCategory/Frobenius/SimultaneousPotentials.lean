/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:07:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PotentialsFromWeights

/-! # A common section for a finite family of ordered systems -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

open Sphere Boundary groupCohomology
open External.Companion (incl)
variable {g h : GroupOf r n}

variable {J : Type} [Group J] {S : Hodge.FourForms V r}

open Filter Topology
variable [FiniteDimensional ℂ V]

/-- Local three-block semisimplicity, a compact realization at the fixed
place and transport for all sufficiently small pentagon words. -/
def Prepared (κ : ℂ ≃+* PadicAlgCl ℓ) (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ ρ : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom ρ ∧
    discrete ρ = τ ∧ Pairs ρ ∧ ∀ᶠ f in 𝓝 (1 : FreePair), PentagonWord f → ∃ U, Framed ρ f U

theorem Testing.compatible (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (w : Controls κ p ρ f)
    (k : Framed ρ f U) (o : Primitive.Choice κ f V r) :
    Compatible o.system.forms f (discrete ρ) := by
  obtain ⟨L,j,m⟩ := w.normal k
  have s := D.suitable_of_primary q w.cont (w.avoid.primary w.cont)
  have h := t.pure_splitting hr w.cont s m (j.transport t w.cont)
  exact ⟨(discrete_ss w.cont).mp h,w.coherent,t.potential hr q ne w j m o⟩

/-- Keep the scalar weight witnessing compatibility. This also allows
combining constraints from different finite lists. -/
theorem simultaneous_choice {ι : Type} [Finite ι] (a : WeightedOrdered r n) (hr : 0 < r)
    (τ : ι → Representation ℂ (Ordered r n) V) (c : ∀ i, Prepared κ (τ i)) :
    ∃ (f : FreePair) (o : Primitive.Choice κ f V r), ∀ i, Compatible o.system.forms f (τ i) := by
  obtain ⟨D,test⟩ := a
  choose R l e s m using c
  have av : ∀ᶠ p : ℕ in atTop, ∀ i, p.Prime → Avoids κ p (R i) :=
    eventually_all.mpr fun i => eventually_avoids (l i)
  obtain ⟨N,bound⟩ := eventually_atTop.mp av
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  have ne : ℓ ≠ p := by omega
  have good : D.GoodPrime p := ⟨q,by omega⟩
  have j : ∀ᶠ f in 𝓝 (1 : FreePair), ∀ i, PentagonWord f → ∃ U, Framed (R i) f U :=
    eventually_all.mpr m
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp j
  obtain ⟨f,y,σ,t⟩ := test ℓ κ p q ne W op one
  obtain ⟨o⟩ := Primitive.choose κ f V hr
  refine ⟨f,o,fun i => ?_⟩
  rw [← e i]
  obtain ⟨U,k⟩ := sub y i t.coherent.pentagon
  exact t.compatible hr good ne
    (t.controls (l i) (bound p (by omega) i q) (s i)) k o

theorem simultaneous {ι : Type} [Finite ι] (a : WeightedOrdered r n) (hr : 0 < r)
    (τ : ι → Representation ℂ (Ordered r n) V) (c : ∀ i, Prepared κ (τ i)) :
    ∃ (S : Hodge.FourForms V r) (f : FreePair), ∀ i, Compatible S f (τ i) := by
  obtain ⟨f,o,h⟩ := simultaneous_choice a hr τ c
  exact ⟨o.system.forms,f,h⟩

end Association

end CatLib.Frobenius.Growth
