/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:05:00 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.CommonChamberSolution

/-! # One solution for an arbitrary family of ordered systems

Only finite subfamilies need a common coefficient place.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


variable {Q : Packets n} {δ : GroupOf r 4 →ₜ* GroupOf r 4}

theorem Single.of_equations (h : Growth.Coordinates.Consequences (fun ν => Single ν Q A) μ) :
    Single μ Q A := by
  have m := (h.mono (Q := fun ν => Hodge.Weighted.System ν V) (fun _ s => s.system)).system
  obtain ⟨_,w⟩ := h.witness
  obtain ⟨s,_⟩ := (Hodge.compatible_iff _ _ _).mp w.solve
  refine ⟨m,(Hodge.compatible_iff _ _ _).mpr ⟨s,fun b => (Chamber.range_iff A Q b m s).mp ?_⟩⟩
  apply h.member
  intro ν a
  obtain ⟨s',t⟩ := (Hodge.compatible_iff _ _ _).mp a.solve
  exact (Chamber.range_iff A Q b a.system s').mpr (t b)

section
open External.Companion External.Companion.Weights Association Sphere Hodge External
variable {ℓ r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ι : Type*} {n : ι → ℕ} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    {A : ∀ i, Representation ℂ (Ordered r (n i)) (V i)}


theorem chamber_family (w : UniformOrdered r) (hr : 0 < r) (hn : ∀ i, 0 < n i)
    (loc : ∀ s : Finset ι, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      ∀ i ∈ s, InterpolableAt κ (A i)) (Q : ∀ i, Packets (n i)) :
    ∃ μ, ∀ i, Single μ (Q i) (A i) := by
  have y (s : Finset ι) : ∃ μ, ∀ i ∈ s, Single μ (Q i) (A i) := by
    obtain ⟨ℓ,o,κ,a⟩ := loc s
    let e := (Fintype.equivFin s).symm
    obtain ⟨μ,z⟩ := common_at_place (κ := κ) (A := fun i => A (e i).val) w hr
      (fun i => hn (e i).val) (fun i => a _ (e i).property) (fun i => Q (e i).val)
    refine ⟨μ,fun i u => ?_⟩
    obtain ⟨j,h⟩ := e.surjective ⟨i,u⟩
    have d := z j
    rw [h] at d
    exact d
  obtain ⟨μ,l⟩ := Growth.Coordinates.common_equations (fun i ν => Single ν (Q i) (A i)) y
  exact ⟨μ,fun i => Single.of_equations (l i)⟩

end


theorem finite_at_interpolates (κ : ℂ ≃+* PadicAlgCl ℓ) (h : (range A).Finite) :
    InterpolableAt κ A :=
  recurrent_at (RepresentationTheory.semisimple_of_finite_image _ h) (finite_at κ h)

theorem uniform_family (w : UniformOrdered r) (hr : 0 < r)
    (P : ChamberInput r → Prop) (fin : ∀ i, (range i.τ).Finite → P i)
    (loc : ∀ s : Finset {i // P i}, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      ∀ i ∈ s, InterpolableAt κ i.val.τ) :
    ∃ μ, ∀ i, P i → Chambers μ i.τ := by
  let I := Σ i : {i // P i}, Packets i.val.n
  let j : I → {i // P i} := Sigma.fst
  obtain ⟨μ,u⟩ := chamber_family (A := fun d : I => (j d).val.τ) w hr
    (fun d => (j d).val.pos) (fun s => by
      obtain ⟨ℓ,e,κ,a⟩ := loc (s.image j)
      exact ⟨ℓ,e,κ,fun i m => a _ (Finset.mem_image_of_mem _ m)⟩) (fun d => d.snd)
  refine ⟨μ,fun i h => ?_⟩
  let A := Representation.trivial ℂ (Ordered r 5) i.V
  have t : (range A).Finite := by
    apply (Set.finite_singleton (1 : End ℂ i.V)).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr rfl
  let d : ChamberInput r := {
    n := 5, pos := by decide, V := i.V, τ := A,
    semi := RepresentationTheory.semisimple_of_finite_image A t }
  exact ⟨(u ⟨⟨d,fin d t⟩,Five.chart⟩).system,fun Q => (u ⟨⟨i,h⟩,Q⟩).solve⟩

theorem uniform_at (κ : ℂ ≃+* PadicAlgCl ℓ) (w : UniformOrdered r) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), InterpolableAt κ τ → Chambers μ τ := by
  obtain ⟨μ,t⟩ := uniform_family w hr (fun i => InterpolableAt κ i.τ)
    (fun _ => finite_at_interpolates κ) (fun _ => ⟨ℓ,‹_›,κ,fun i _ => i.property⟩)
  exact ⟨μ,fun n hn V _ _ _ τ h => t
    { n := n, pos := hn, V := V, τ := τ, semi := h.semi (w.at_length hn) } h⟩

theorem uniform (w : UniformOrdered r) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), Interpolable τ → Chambers μ τ := by
  obtain ⟨μ,t⟩ := uniform_family w hr (fun i => Interpolable i.τ)
    (fun _ => finite_interpolable) (fun s => by
      obtain ⟨ℓ,o,κ,h⟩ := common_place (A := fun i : s => i.val.val.τ) (fun i => i.val.property)
      exact ⟨ℓ,o,κ,fun i m => h ⟨i,m⟩⟩)
  exact ⟨μ,fun n hn V _ _ _ τ h => t
    { n := n, pos := hn, V := V, τ := τ, semi := h.semi (w.at_length hn) } h⟩
end CatLib.Frobenius.Growth.Torus
