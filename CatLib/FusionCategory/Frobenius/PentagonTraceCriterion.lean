/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:15:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedPentagonFault

/-! # A discreteness criterion for natural sections on the pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

namespace Move
open AlgebraicPoints Filter
variable {A B : Representation ℂ (Ordered r 5) V} [FiniteDimensional ℂ V]

def values (A : Representation ℂ (Ordered r 5) V) (g : Ordered r 5) : Set ℂ :=
  {x | ∃ B, LocalType A B ∧ NumberFault B ∧ character B g = x}

theorem infinite (w : UniformOrdered r) (hr : 0 < r) (s : A.IsSemisimpleRepresentation)
    (m : NumberAction A) (c : PlaceBounded κ.toRingHom A) (k : ¬ AtPlace κ A) :
    ∃ g, (values A g).Infinite := by
  have := ordered_fg r 5
  obtain ⟨R,l,e⟩ := extend_bounded κ A c
  rw [← e] at s k m ⊢
  obtain ⟨σ,g,_,j,u⟩ := orbit hr w l s k (1 : GroupOf r 5 →ₜ* Unit)
  refine ⟨g,fun h => j (h.subset ?_)⟩
  rintro _ ⟨i,rfl⟩
  by_contra v
  obtain ⟨a,t,n,y⟩ := ((keep_type m (u i).1).and
    ((specialize_fault (u i).2).and (avoid_trace h v))).exists
  exact y ⟨_,t,n,rfl⟩

theorem infinite_edges (w : UniformOrdered r) (hr : 0 < r)
    (s : A.IsSemisimpleRepresentation) (m : NumberAction A) (k : ¬ EdgeSemisimple A Five.chart) :
    ∃ g, (values A g).Infinite := by
  have := ordered_fg r 5
  obtain ⟨_,_,κ,c⟩ := common_bounded (fun _ : Unit => A)
  exact infinite w hr s m (c ()) fun a => k a.1

theorem infinite_samples (w : UniformOrdered r) (hr : 0 < r)
    (d : Sample r V) (m : NumberAction d.ρ) (k : ¬ d.InSpan) :
    ∃ g, (values d.ρ g).Infinite := by
  have := ordered_fg r 5
  have := ordered_fg r 4
  obtain ⟨L,v,a⟩ := generator_test d.ρ
  obtain ⟨M,u,b⟩ := generator_test d.σ
  obtain ⟨ℓ,_,κ,y⟩ := BoundedPlace.finite _ (v.union u)
  apply infinite w hr d.ss m (a ℓ κ fun x h => y x (Or.inl h))
  exact fun h => k (sample_of_place d h (b ℓ κ fun x z => y x (Or.inr z)))

/-- For fixed dimension, image algebra and local conjugacy classes it
suffices to bound the number of traces separately at each group element. -/
def FinitePentagonTraces (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Representation ℂ (Ordered r 5) V), A.IsSemisimpleRepresentation → NumberAction A →
    ∀ g, (values A g).Finite

theorem finite_iff (w : UniformOrdered r) (hr : 0 < r) :
    PentagonTests r ↔ FinitePentagonTraces r := by
  constructor
  · intro t V _ _ _ A s m g
    obtain ⟨e,f⟩ := (Weighted.pentagon_iff hr).mp t
    apply Set.finite_empty.subset
    rintro _ ⟨B,l,⟨_,k|⟨_,_,_,d,_,_,v⟩⟩,rfl⟩
    · exact (k (e V B l.1)).elim
    exact (v (f _ d)).elim
  intro h
  apply (AlgebraicPoints.number_pentagon_iff hr).mpr
  constructor
  · intro V _ _ _ A s m _
    by_contra k
    obtain ⟨g,y⟩ := infinite_edges w hr s m k
    exact y (h V A s m g)
  intro V _ _ _ d m _
  by_contra k
  obtain ⟨K,q,a,_⟩ := m
  have n : NumberAction d.ρ := ⟨K,q,a⟩
  obtain ⟨g,y⟩ := infinite_samples w hr d n k
  exact y (h V d.ρ d.ss n g)

end Move

end Association

end CatLib.Frobenius.Growth
