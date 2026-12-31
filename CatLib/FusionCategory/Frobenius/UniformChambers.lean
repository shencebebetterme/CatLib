/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformOrdered

/-! # One four-point section across all lengths, ranks and marked chambers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge External Hodge.Weighted
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

/-- Arbitrary collections of systems. Only each finite subcollection
has to admit a common coefficient place, and there is no bound on
the number of strands or on the rank. -/
theorem UniformOrdered.family (a : UniformOrdered r) (hr : 0 < r)
    {ι : Type*} {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)) (hn : ∀ i, 0 < n i)
    (s : ∀ i, (A i).IsSemisimpleRepresentation)
    (loc : ∀ u : Finset ι, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      ∀ i ∈ u, RecurrentAt κ (A i)) :
    ∃ μ, ∀ i, Chambers μ (A i) := by
  have h (u : Finset ι) : ∃ μ, ∀ i ∈ u, Chambers μ (A i) := by
    obtain ⟨ℓ,_,κ,t⟩ := loc u
    obtain ⟨μ,f,q⟩ := a.at_place hr (A := fun i : u => A i.val)
      (fun i => hn _) (fun i => s _) (κ := κ) (fun i => t _ i.property)
    refine ⟨μ,fun i m => ?_⟩
    obtain ⟨w,b⟩ := q ⟨i,m⟩
    exact ⟨w,b.every_chamber⟩
  obtain ⟨μ,t⟩ := Coordinates.common_equations (fun i ν => Chambers ν (A i)) h
  exact ⟨μ,fun i => chambers_of_equations (t i)⟩

structure ChamberInput (r : ℕ) where
  n : ℕ
  pos : 0 < n
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  τ : Representation ℂ (Ordered r n) V
  semi : τ.IsSemisimpleRepresentation

attribute [instance] ChamberInput.add ChamberInput.mod ChamberInput.finite

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V}

theorem UniformOrdered.recurrent (a : UniformOrdered r) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
          RecurrentPlaces τ → Chambers μ τ := by
  let I := {i : ChamberInput r // RecurrentPlaces i.τ}
  obtain ⟨μ,t⟩ := a.family hr (fun i : I => i.val.τ) (fun i => i.val.pos) (fun i => i.val.semi)
    (fun u => by
      obtain ⟨ℓ,o,κ,h⟩ := one_place (A := fun i : u => i.val.val.τ) (fun i => i.val.property)
      exact ⟨ℓ,o,κ,fun i m => h ⟨i,m⟩⟩)
  exact ⟨μ,fun n hn V _ _ _ τ s h =>
    t ⟨{ n := n, pos := hn, V := V, τ := τ, semi := s },h⟩⟩

theorem UniformOrdered.fixed_place (a : UniformOrdered r) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), τ.IsSemisimpleRepresentation →
          RecurrentAt κ τ → Chambers μ τ := by
  let I := {i : ChamberInput r // RecurrentAt κ i.τ}
  obtain ⟨μ,t⟩ := a.family hr (fun i : I => i.val.τ) (fun i => i.val.pos) (fun i => i.val.semi)
    (fun _ => ⟨ℓ,‹_›,κ,fun i _ => i.property⟩)
  exact ⟨μ,fun n hn V _ _ _ τ s h =>
    t ⟨{ n := n, pos := hn, V := V, τ := τ, semi := s },h⟩⟩

/-- The quantifiers of StandardChamber on the finite and rigid classes.
One scalar functional even works simultaneously in every dimension. -/
theorem UniformOrdered.sections (a : UniformOrdered r) (hr : 0 < r) :
    ∃ μ : Hodge.Weighted.Weights (Ordered r 4),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        ∃ h : Hodge.Weighted.System μ V, ∀ {n : ℕ}, 5 ≤ n →
          ∀ τ : Representation ℂ (Ordered r n) V,
            (Set.range τ).Finite ∨ (τ.IsSemisimpleRepresentation ∧ RigidSummands τ) →
              ∀ p : Packets n, Hodge.Compatible h.forms τ p := by
  obtain ⟨μ,m⟩ := a.recurrent hr
  refine ⟨μ,fun V _ _ _ => ?_⟩
  let R := Representation.trivial ℂ (Ordered r 5) V
  have f : (Set.range R).Finite := by
    apply (Set.finite_singleton (1 : Module.End ℂ V)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  refine ⟨(m 5 (by decide) V R (RepresentationTheory.semisimple_of_finite_image R f)
    (finite_good f)).system,?_⟩
  intro n hn τ t
  rcases t with l|⟨s,u⟩
  · exact (m n (by omega) V τ (RepresentationTheory.semisimple_of_finite_image τ l)
      (finite_good l)).solve
  exact (m n (by omega) V τ s (u.good s)).solve

end Association

end CatLib.Frobenius.Growth
