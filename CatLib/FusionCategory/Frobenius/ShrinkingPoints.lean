/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:41:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkingRoots
public import CatLib.FusionCategory.Frobenius.ChartInertia

/-! # Specializing complex lifts of shrinking loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Shrinking

open Filter Topology
open scoped unitInterval

variable {α : Type} {u : Ultrafilter α} {R S : Type} [CommRing R] [CommRing S]

variable {ℓ : α → I → S →+* ℂ} {T : Subring ℂ}

def Converges (u : Ultrafilter α) (w : α → I → ℂ) (a : ℂ) : Prop :=
  ∀ t : α → I, Tendsto (fun i => w i (t i)) (u : Filter α) (𝓝 a)

def settles (u : Ultrafilter α) (ℓ : α → I → S →+* ℂ) (T : Subring ℂ) : Subring S where
  carrier := {x | ∃ a ∈ T, Converges u (fun i t => ℓ i t x) a}
  one_mem' := ⟨1,T.one_mem,fun _ => by simp⟩
  zero_mem' := ⟨0,T.zero_mem,fun _ => by simp⟩
  neg_mem' := by
    rintro x ⟨a,m,t⟩
    exact ⟨-a,T.neg_mem m,fun s => by simp only [map_neg]; exact (t s).neg⟩
  add_mem' := by
    rintro x y ⟨a,m,t⟩ ⟨b,n,r⟩
    exact ⟨a+b,T.add_mem m n,fun s => by simp only [map_add]; exact (t s).add (r s)⟩
  mul_mem' := by
    rintro x y ⟨a,m,t⟩ ⟨b,n,r⟩
    exact ⟨a*b,T.mul_mem m n,fun s => by simp only [map_mul]; exact (t s).mul (r s)⟩

theorem point (h : ∀ z, z ∈ settles u ℓ T) :
    ∃ ψ : S →+* ℂ, (∀ x, Converges u (fun i t => ℓ i t x) (ψ x)) ∧ ∀ x, ψ x ∈ T := by
  choose v mem t using show ∀ x, ∃ a ∈ T, Converges u (fun i t => ℓ i t x) a from h
  let z : α → I := fun _ => 0
  let ψ : S →+* ℂ :=
    { toFun := v
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (t _ z) tendsto_const_nhds
        (Eventually.of_forall fun i => map_zero _)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (t _ z) tendsto_const_nhds
        (Eventually.of_forall fun i => map_one _)
      map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (t _ z) ((t x z).add (t y z))
        (Eventually.of_forall fun i => map_add _ _ _)
      map_mul' := fun x y => tendsto_nhds_unique_of_eventuallyEq (t _ z) ((t x z).mul (t y z))
        (Eventually.of_forall fun i => map_mul _ _ _) }
  exact ⟨ψ,t,mem⟩

variable {j : R →+* S}

theorem specialize (int : j.IsIntegral)
    (cont : ∀ i a, Continuous (fun t => ℓ i t a))
    (base : ∀ x, j x ∈ settles u ℓ T) :
    ∃ ψ : S →+* ℂ, (∀ x, Converges u (fun i t => ℓ i t x) (ψ x)) ∧ ∀ x, ψ (j x) ∈ T := by
  obtain ⟨f,h,m⟩ := point (ℓ := fun i t => (ℓ i t).comp j) (u := u) (T := T) base
  have limits (a : S) : a ∈ settles u ℓ ⊤ := by
    obtain ⟨P,mon,r⟩ := int a
    obtain ⟨b,hb⟩ := same_limit (u := u) (fun i t => ℓ i t a) (fun i => cont i a)
      (Polynomial.finite_setOfPred_isRoot (mon.map f).ne_zero) (by
        intro t
        refine bounded_root mon (f := fun i => (ℓ i (t i)).comp j) (g := f)
          (fun x => h x t) (fun i => ?_)
        rw [← Polynomial.hom_eval₂,r,map_zero])
    exact ⟨b,Subring.mem_top _,hb⟩
  obtain ⟨ψ,l,_⟩ := point limits
  refine ⟨ψ,l,fun x => ?_⟩
  have e : ψ (j x) = f x := tendsto_nhds_unique (l _ 0) (h x 0)
  exact e.symm ▸ m x

theorem inert (int : j.IsIntegral) (cont : ∀ i a, Continuous (fun t => ℓ i t a))
    (base : ∀ x, j x ∈ settles u ℓ T) {g : RingAut S}
    (endpoints : ∀ i a, ℓ i 1 (g a) = ℓ i 0 a) :
    ∃ ψ : S →+* ℂ, Inert ψ g ∧ ∀ x, ψ (j x) ∈ T := by
  obtain ⟨ψ,l,h⟩ := specialize int cont base
  exact ⟨ψ,fun x => tendsto_nhds_unique_of_eventuallyEq (l _ 1) (l _ 0)
    (Eventually.of_forall fun i => endpoints i x),h⟩

end Shrinking

end CatLib.Frobenius.External.Companion.Specialization
