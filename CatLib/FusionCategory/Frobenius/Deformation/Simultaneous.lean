/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:12:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.OrderedMotions

/-! # One four-point functional for every five-point system

Finite collections of different ranks embed in one block representation.
The scalar equations defining a common section then give one functional
simultaneously for an arbitrary collection.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

open Axes Module groupCohomology Growth Growth.Association Growth.Association.Move Growth.Torus
open Sphere Hodge Hodge.Weighted External External.Companion External.Companion.Weights
variable {r n : ℕ} {G V W D : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {A : Representation ℂ (Ordered r n) V}
    {B : Representation ℂ (Ordered r n) W}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {Q : Packets n}
variable {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}
    {J : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

section
variable {X : D → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {T : ∀ i, Representation ℂ G (X i)}

def blocks (T : ∀ i, Representation ℂ G (X i)) : Representation ℂ G (∀ i, X i) where
  toFun g := LinearMap.pi fun i => (T i g).comp (LinearMap.proj i)
  map_one' := LinearMap.ext fun v => funext fun i => by
    change T i 1 (v i) = v i
    rw [map_one,End.one_apply]
  map_mul' g h := LinearMap.ext fun v => funext fun i => by
    change T i (g*h) (v i) = T i g (T i h (v i))
    rw [map_mul,End.mul_apply]

omit [Fintype D] in
theorem blocks_summand (T : ∀ i, Representation ℂ G (X i)) (i : D) :
    Summand (T i) (blocks T) := by
  refine ⟨LinearMap.single (R := ℂ) (φ := X) i,LinearMap.proj i,fun x => by simp,fun g v => ?_,fun _ _ => rfl⟩
  funext j
  change Pi.single i (T i g v) j = T j g (Pi.single i v j)
  by_cases e : j = i
  · subst j; simp
  simp [Pi.single_eq_of_ne e]

theorem blocks_ss (s : ∀ i, (T i).IsSemisimpleRepresentation) :
    (blocks T).IsSemisimpleRepresentation := by
  let p := LinearMap.single (R := ℂ) (φ := X)
  refine Disk.Slots.by_images X _ T p ?_ (fun v => ⟨v,LinearMap.sum_single_apply _ v⟩) s
  intro i g v
  funext j
  change Pi.single i (T i g v) j = T j g (Pi.single i v j)
  by_cases e : j = i
  · subst j; simp
  simp [Pi.single_eq_of_ne e]

variable [∀ i, FiniteDimensional ℂ (X i)]

theorem ArithmeticOrdered.finite_five (a : ArithmeticOrdered r 5) (hr : 0 < r)
    (A : ∀ i, Representation ℂ (Ordered r 5) (X i)) (s : ∀ i, (A i).IsSemisimpleRepresentation) :
    ∃ μ, ∀ i, Chambers μ (A i) := by
  obtain ⟨μ,h⟩ := a.single hr (blocks_ss s) Five.chart
  obtain ⟨e⟩ := padic_iso 2
  obtain ⟨ν,t⟩ := Growth.Coordinates.all_ranks hr e id
  have c := Single.correct hr (t.system hr _) h.conditions.1 h.conditions.2
  refine ⟨Correction.adjust μ ν,fun i => ⟨Correction.system (t.system hr _) μ,fun Q => ?_⟩⟩
  rw [Q.unique_five]
  exact (c.project (blocks_summand A i) (Correction.system (t.system hr _) μ)).solve

end

theorem ArithmeticOrdered.family_five (a : ArithmeticOrdered r 5) (hr : 0 < r)
    {ι : Type*} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    [∀ i, FiniteDimensional ℂ (X i)] (A : ∀ i, Representation ℂ (Ordered r 5) (X i))
    (s : ∀ i, (A i).IsSemisimpleRepresentation) :
    ∃ μ, ∀ i, Chambers μ (A i) := by
  have h (u : Finset ι) : ∃ μ, ∀ i ∈ u, Chambers μ (A i) := by
    let b := (Fintype.equivFin u).symm
    obtain ⟨μ,t⟩ := a.finite_five hr (fun j => A (b j)) (fun j => s _)
    refine ⟨μ,fun i m => ?_⟩
    obtain ⟨j,l⟩ := b.surjective ⟨i,m⟩
    exact Eq.mp (congrArg (fun z : u => Chambers μ (A z.val)) l) (t j)
  obtain ⟨μ,k⟩ := Growth.Coordinates.common_equations (fun i ν => Chambers ν (A i)) h
  exact ⟨μ,fun i => chambers_of_equations (k i)⟩

end CatLib.Frobenius.Deformation
