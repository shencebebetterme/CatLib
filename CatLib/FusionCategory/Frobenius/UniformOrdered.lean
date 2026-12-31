/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:23:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChamberEquations
public import CatLib.FusionCategory.Frobenius.RigidCohomology

/-! # Choosing one arithmetic word for different ordered groups -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Filter Topology
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

/-- Charts may depend on the length, but all the operators at one
coefficient place can use the same two-generator word. -/
def UniformOrdered (r : ℕ) : Prop :=
  ∃ D : ∀ n : ℕ, 0 < n → Pencil.Chart first (GroupOf r n),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ), p.Prime → ℓ ≠ p →
    ∀ U : Set FreePair, IsOpen U → 1 ∈ U →
      ∃ f ∈ U, ∀ (n : ℕ) (hn : 0 < n), ∃ σ, Testing κ p r n (D n hn) f σ

theorem UniformOrdered.at_length (h : UniformOrdered r) {n : ℕ} (hn : 0 < n) :
    WeightedOrdered r n := by
  obtain ⟨D,e⟩ := h
  refine ⟨D n hn,fun ℓ _ κ p hp ne U op one => ?_⟩
  obtain ⟨f,u,t⟩ := e ℓ κ p hp ne U op one
  exact ⟨f,u,t n hn⟩


section
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (Ordered r n) V}

/-- Every sufficiently small testing word has a positive return time.
Neither the return time nor the comparison matrix is fixed in advance. -/
def RecurrentAt (κ : ℂ ≃+* PadicAlgCl ℓ) (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ ρ : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom ρ ∧
    discrete ρ = τ ∧ ∀ᶠ f in 𝓝 (1 : FreePair), ∀ p D σ, Testing κ p r n D f σ → Returns σ ρ

/-- Recurrence holds whenever a finite list of complex numbers is integral
at the chosen coefficient place. This allows one place for any finite list
of representations on possibly different groups and spaces. -/
def RecurrentPlaces (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
    (∀ x ∈ S, ‖κ x‖ ≤ 1) → RecurrentAt κ τ

variable [FiniteDimensional ℂ V]

theorem Transportable.recurrent (h : Transportable κ τ) : RecurrentAt κ τ := by
  obtain ⟨ρ,c,y,u⟩ := h
  refine ⟨ρ,c,y,?_⟩
  filter_upwards [u] with f l
  intro p D σ t
  obtain ⟨U,k⟩ := l t.coherent.pentagon
  exact ⟨1,Nat.one_pos,U,k.unit,fun g => by rw [iterate_one]; exact k.transport t c g⟩

theorem RigidSummands.recurrent (s : τ.IsSemisimpleRepresentation) (h : RigidSummands τ)
    (b : PlaceBounded κ.toRingHom τ) : RecurrentAt κ τ := by
  have := ordered_fg r n
  obtain ⟨ρ,c,y⟩ := extend_bounded κ τ b
  rw [← y] at s h
  exact ⟨ρ,c,y,Eventually.of_forall fun _ _ _ _ t => h.returns s c t.onto⟩

theorem RigidSummands.good (s : τ.IsSemisimpleRepresentation) (h : RigidSummands τ) :
    RecurrentPlaces τ := by
  have := ordered_fg r n
  obtain ⟨S,m,t⟩ := generator_test τ
  exact ⟨S,m,fun ℓ _ κ b => h.recurrent s (t ℓ κ b)⟩

theorem finite_good (h : (Set.range τ).Finite) : RecurrentPlaces τ := by
  refine ⟨∅,Set.finite_empty,fun ℓ _ κ _ => Transportable.recurrent ?_⟩
  obtain ⟨R,c,e,_,w⟩ := finite_prepared κ τ h
  exact ⟨R,c,e,w⟩

end

variable {ι : Type*} [Finite ι] {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}


omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem one_place (h : ∀ i, RecurrentPlaces (A i)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ), ∀ i, RecurrentAt κ (A i) := by
  choose S m t using h
  obtain ⟨ℓ,e,κ,l⟩ := BoundedPlace.finite _ (Set.finite_iUnion m)
  exact ⟨ℓ,e,κ,fun i => t i ℓ κ fun x u => l x (Set.mem_iUnion.mpr ⟨i,u⟩)⟩

theorem UniformOrdered.at_place (a : UniformOrdered r) (hr : 0 < r) (hn : ∀ i, 0 < n i)
    (s : ∀ i, (A i).IsSemisimpleRepresentation) (h : ∀ i, RecurrentAt κ (A i)) :
    ∃ μ f, ∀ i, ∃ m : Hodge.Weighted.System μ (V i), Compatible m.forms f (A i) := by
  choose R l e j using h
  obtain ⟨D,test⟩ := a
  have av : ∀ᶠ p : ℕ in atTop, ∀ i, p.Prime →
      Avoids κ p (R i) ∧ (D (n i) (hn i)).GoodPrime p := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_avoids (l i),
      eventually_gt_atTop (Nat.card (Equiv.Perm (D (n i) (hn i)).Sheets))] with p b u
    exact fun q => ⟨b q,q,u⟩
  obtain ⟨N,bound⟩ := eventually_atTop.mp av
  obtain ⟨p,hp,q⟩ := Nat.exists_infinite_primes (max N (ℓ+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (eventually_all.mpr j)
  obtain ⟨f,y,t⟩ := test ℓ κ p q (by omega) W op one
  obtain ⟨μ,w⟩ := Coordinates.all_ranks hr κ (Primitive.forward f)
  refine ⟨μ,f,fun i => ?_⟩
  obtain ⟨σ,u⟩ := t (n i) (hn i)
  obtain ⟨b,g⟩ := bound p (by omega) i q
  exact ⟨w.system hr _,u.periodic_potential hr g (by omega) w (s i)
    ⟨R i,l i,e i,b,sub y i p _ σ u⟩⟩

end Association

end CatLib.Frobenius.Growth
