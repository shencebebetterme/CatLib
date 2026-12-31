/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:44:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SplittingOnIntervals
public import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection

/-! # Global hypotheses for compatible forms and boundary detection -/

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

variable [FiniteDimensional ℂ V]


open Sphere Hodge External Filter Topology

/-- A continuous realization at one place with a comparison for each
sufficiently small pentagon word. No splitting conditions are imposed. -/
def Transportable (κ : ℂ ≃+* PadicAlgCl ℓ) (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ ρ : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom ρ ∧
    discrete ρ = τ ∧ ∀ᶠ f in 𝓝 (1 : FreePair), PentagonWord f → ∃ U, Framed ρ f U

variable {τ : Representation ℂ (Ordered r n) V}

theorem Transportable.prepared (h : Transportable κ τ) (a : WeightedOrdered r n)
    (s : τ.IsSemisimpleRepresentation) : Prepared κ τ := by
  obtain ⟨ρ,l,rfl,m⟩ := h
  obtain ⟨D,test⟩ := a
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_avoids l)
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (ℓ+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp m
  obtain ⟨f,y,σ,t⟩ := test ℓ κ p q (by omega) W op one
  obtain ⟨U,k⟩ := sub y t.coherent.pentagon
  exact ⟨ρ,l,rfl,t.pairs l (bound p (by omega) q) ((discrete_ss l).mpr s) k,m⟩

theorem prepared_iff (a : WeightedOrdered r n) (hr : 0 < r) :
    Prepared κ τ ↔ τ.IsSemisimpleRepresentation ∧ Transportable κ τ := by
  refine ⟨fun h => ?_,fun h => h.2.prepared a h.1⟩
  obtain ⟨_,_,t⟩ := h.compatible a hr
  obtain ⟨ρ,l,e,_,m⟩ := h
  exact ⟨t.semi,ρ,l,e,m⟩

theorem Transportable.fan (h : Transportable κ τ) (a : WeightedOrdered r n)
    (hr : 0 < r) (s : τ.IsSemisimpleRepresentation) : FanDetection τ :=
  (h.prepared a s).fan a hr

theorem transportable_pentagon (a : WeightedOrdered r 5) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V,
      ρ.IsSemisimpleRepresentation → Transportable κ ρ →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h := by
  obtain ⟨S,k⟩ := prepared_pentagon a hr κ V
  exact ⟨S,fun ρ s h => k ρ (h.prepared a s)⟩

/-- For detection on one system, a single comparison at a good prime,
with no family of nearby words, already suffices. -/
theorem Testing.fan (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (l : PlaceContinuous κ.toRingHom ρ)
    (av : Avoids κ p ρ) (s : ρ.IsSemisimpleRepresentation) (k : Framed ρ f U) :
    FanDetection (discrete ρ) := by
  obtain ⟨o⟩ := Primitive.choose κ f V hr
  exact (t.compatible hr q ne (t.controls l av (t.pairs l av s k)) k o).fan

theorem exceptional_iff (a : WeightedOrdered r n) (hr : 0 < r) :
    ExceptionalFans n r ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible → (Set.range τ).Infinite →
        (∀ ℓ [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ), ¬ Transportable κ τ) → FanDetection τ := by
  constructor
  · intro h V _ _ _ τ i m j
    exact h _ τ i m fun ℓ _ κ k => j ℓ κ ((prepared_iff a hr).mp k).2
  intro h V _ _ _ τ i m j
  have s : τ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) τ.asModule := inferInstance
    infer_instance
  exact h _ τ i m fun ℓ _ κ k => j ℓ κ (k.prepared a s)

end Association

end CatLib.Frobenius.Growth
