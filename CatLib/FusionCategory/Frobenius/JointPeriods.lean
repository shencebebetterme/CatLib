/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:57:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleSplitting
public import CatLib.FusionCategory.Frobenius.NaturalPeriod

/-! # Choosing natural four-point representatives for a finite family at once -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open Representation Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 650000

variable {ι V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (σ : ι → Representation ℂ (Ordered r 4) V)

def combine : Representation ℂ (Ordered r 4) (ι → V) where
  toFun g := LinearMap.pi fun i => (σ i g).comp (LinearMap.proj i)
  map_one' := by
    ext x i
    change σ i 1 (x i) = x i
    rw [map_one,Module.End.one_apply]
  map_mul' g h := by
    ext x i
    change σ i (g*h) (x i) = σ i g (σ i h (x i))
    rw [map_mul,Module.End.mul_apply]

local notation "J" => combine σ
local notation "E" => LinearMap.single (R := ℂ) (φ := fun _ : ι => V)

theorem single_equivariant (i : ι) (g : Ordered r 4) (x : V) :
    (E i) (σ i g x) = J g (E i x) := by
  ext j
  change E i (σ i g x) j = σ j g (E i x j)
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

theorem combine_ss [Fintype ι] (ss : ∀ i, (σ i).IsSemisimpleRepresentation) :
    (J).IsSemisimpleRepresentation := by
  refine Disk.Slots.by_images (fun _ => V) _ σ (fun i => E i) (single_equivariant σ) ?_ ss
  exact fun v => ⟨v,LinearMap.sum_single_apply (fun _ : ι => V) v⟩

/-- It suffices to intertwine the two endpoint operators. -/
theorem by_endpoints {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Ordered r 4) V} {τ : Representation ℂ (Ordered r 4) W}
    (u : V →ₗ[ℂ] W) (h₀ : ∀ x, u (ρ (zero r) x) = τ (zero r) (u x))
    (h₁ : ∀ x, u (ρ (one r) x) = τ (one r) (u x))
    (g : Ordered r 4) (x : V) : u (ρ g x) = τ g (u x) := by
  have hg : g ∈ Subgroup.closure (insert (zero r) (insert (one r) ∅)) := by
    rw [generate]; trivial
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    rcases hg with (rfl|rfl|he)
    · exact h₀ x
    · exact h₁ x
    · exact he.elim
  | one => rw [map_one,map_one,Module.End.one_apply,Module.End.one_apply]
  | mul g h _ _ a b =>
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,a,b]
  | inv g _ a =>
    have eq := congrArg (τ g⁻¹) (a (ρ g⁻¹ x))
    rw [Representation.self_inv_apply,Representation.inv_self_apply] at eq
    exact eq.symm

theorem map_ambiguity {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Ordered r 4) V} {τ : Representation ℂ (Ordered r 4) W}
    (u : V →ₗ[ℂ] W) (h : ∀ g x, u (ρ g x) = τ g (u x))
    {x : V} (hx : x ∈ ambiguity (Rep.of ρ)) : u x ∈ ambiguity (Rep.of τ) := by
  have fixed (g) (v : V) (hv : ρ g v - v = 0) : τ g (u v) - u v = 0 := by
    rw [← h,sub_eq_zero.mp hv,sub_self]
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,fixed (zero r) v hv,_,fixed (one r) w hw,(map_add u _ _).symm⟩

structure Joint (P : ι → Module.End ℂ V) : Prop where
  kill : ∀ i x, x ∈ ambiguity (Rep.of (σ i)) → P i x = 0
  diff : ∀ i x, x - P i x ∈ ambiguity (Rep.of (σ i))
  natural : ∀ (i j : ι) (u : Module.End ℂ V), (∀ g x, u (σ i g x) = σ j g (u x)) →
    ∀ x, P j (u x) = u (P i x)

theorem joint [Finite ι] [FiniteDimensional ℂ V]
    (ss : ∀ i, (σ i).IsSemisimpleRepresentation) : ∃ P, Joint σ P := by
  let := Fintype.ofFinite ι
  have : FiniteDimensional ℂ (Rep.of J) := inferInstanceAs (FiniteDimensional ℂ (ι → V))
  obtain ⟨N⟩ := normalization (Rep.of J) (combine_ss σ ss)
  let p (i : ι) : (ι → V) →ₗ[ℂ] V := LinearMap.proj i
  let P (i : ι) : Module.End ℂ V := (p i).comp (N.proj.comp (E i))
  refine ⟨P,?_,?_,?_⟩
  · intro i x hx
    change p i (N.proj (E i x)) = 0
    rw [N.kill _ (map_ambiguity _ (single_equivariant σ i) hx),map_zero]
  · intro i x
    have h := map_ambiguity (ρ := J) (τ := σ i) (p i) (fun _ _ => rfl) (N.diff (E i x))
    rwa [map_sub,show p i (E i x) = x from Pi.single_eq_same ..] at h
  · intro i j u hu x
    let U := (E j).comp (u.comp (p i))
    have he (g) (v : ι → V) : U (J g v) = J g (U v) := by
      change E j (u (σ i g (v i))) = J g (E j (u (v i)))
      rw [hu,single_equivariant]
    let q := U.intertwiningMap_of_isIntertwiningMap J J he
    have h := congrArg (p j) (N.natural q (E i x))
    change p j (N.proj (E j (u (p i (E i x))))) = p j (E j (u (P i x))) at h
    rwa [show p i (E i x) = x from Pi.single_eq_same ..,
      show p j (E j (u (P i x))) = _ from Pi.single_eq_same ..] at h

end CatLib.Frobenius.Sphere.Four
