/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:49:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian
public import Mathlib.CategoryTheory.Simple

/-! # Simplicity of connected minuscule modules

On a minuscule module `Eᵢ Fᵢ`, `Fᵢ Eᵢ` and their joint complement
separate the three possible coordinates of a weight. Products give
rank-one projections without interpolating toral eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u

/-- A nonzero finite representation is simple if every nonzero vector generates it. -/
theorem FiniteModuleRep.simple_of_cyclic {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (X : FiniteModuleRep k A) (x : X.V) (hx : x ≠ 0)
    (h : ∀ y : X.V, y ≠ 0 → ∀ z : X.V, ∃ r, X.ρ r y = z) : Simple X := by
  constructor
  intro Y f _
  constructor
  · intro hf e
    have eq : 𝟙 X = 0 := (IsIso.inv_hom_id f).symm.trans
      ((congrArg (fun g => inv f ≫ g) e).trans Limits.comp_zero)
    exact hx (congrArg (fun g : X ⟶ X => g.hom.hom x) eq)
  · intro hf
    have hne : ∃ y, f.hom.hom y ≠ 0 := by
      by_contra! hn
      exact hf (FiniteModuleRep.hom_ext (ModuleCat.hom_ext (LinearMap.ext hn)))
    obtain ⟨y,hy⟩ := hne
    have surj : Function.Surjective f.hom.hom := by
      intro z
      obtain ⟨r,hr⟩ := h _ hy z
      exact ⟨Y.ρ r y, (f.comm r y).trans hr⟩
    have : Epi f := by
      constructor
      intro Z g l e
      apply FiniteModuleRep.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := surj z
      exact congrArg (fun a : Y ⟶ Z => a.hom.hom w) e
    exact isIso_of_mono_of_epi f

namespace QuantumGroup.MinusculeOrbit
open Lusztig
variable {k ι Ω : Type u} [Field k] [Fintype Ω] [DecidableEq Ω]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω)
local notation "X" => o.representation D
local notation "B" => o.basis D

private def nodeProjection (i : ι) (m : ℤ) : Specialized D :=
  let up := dp D .pos i 1
  let down := dp D .neg i 1
  if m = 1 then up * down else if m = -1 then down * up else 1 - up * down - down * up

omit [Fintype Ω] [DecidableEq Ω] in
private theorem coord_cases (a : Ω) (i : ι) :
    o.label a i = -1 ∨ o.label a i = 0 ∨ o.label a i = 1 := by
  have := o.bound a i
  omega

private theorem nodeProjection_basis (i : ι) (a b : Ω) :
    (X).ρ (nodeProjection D i (o.label a i)) (B b) =
      if o.label b i = o.label a i then B b else 0 := by
  rcases o.coord_cases D a i with ha | ha | ha <;>
    rcases o.coord_cases D b i with hb | hb | hb <;>
    norm_num [nodeProjection, ha, hb, Module.End.mul_apply, dp_one_basis,
      source, coord_self, reflect_twice]

variable [Fintype ι]

/-- Each orbit basis line is cut out by an element of the quantum group. -/
theorem projector (a : Ω) :
    ∃ r, ∀ b, (X).ρ r (B b) = if b = a then B b else 0 := by
  classical
  have h (s : Finset ι) : ∃ r, ∀ b,
      (X).ρ r (B b) = if ∀ i ∈ s, o.label b i = o.label a i then B b else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,fun b => by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨nodeProjection D i (o.label a i) * r, fun b => ?_⟩
      simp only [map_mul, Module.End.mul_apply, hr, apply_ite, nodeProjection_basis, map_zero,
        Finset.forall_mem_insert]
      split_ifs <;> first | rfl | tauto
  obtain ⟨r,hr⟩ := h Finset.univ
  exact ⟨r, fun b => by
    simpa only [Finset.mem_univ, forall_const, ← funext_iff, o.label.injective.eq_iff] using hr b⟩

/-- A nonzero vector generates a basis vector by projection and rescaling. -/
theorem generates_basis (v : (X).V) (hv : v ≠ 0) :
    ∃ a r, (X).ρ r v = B a := by
  have h : ∃ a, (B).repr v a ≠ 0 := by
    by_contra! h
    exact hv ((B).ext_elem fun a => by simp [h])
  obtain ⟨a,ha⟩ := h
  obtain ⟨r,hr⟩ := o.projector D a
  have e : (X).ρ r v = (B).repr v a • B a := by
    conv_lhs => rw [← (B).sum_repr v]
    rw [map_sum]
    simp [hr, smul_ite]
  exact ⟨a,((B).repr v a)⁻¹ • r,by
    rw [map_smul, LinearMap.smul_apply, e, inv_smul_smul₀ ha]⟩

omit [Fintype ι] in
theorem reflection_step (i : ι) (a : Ω) :
    ∃ r, (X).ρ r (B a) = B (o.reflect i a) := by
  rcases o.coord_cases D a i with h | h | h
  · exact ⟨dp D .pos i 1, by rw [dp_one_basis, source, ite_eq_left h]⟩
  · have e : o.reflect i a = a := by
      apply o.label.injective
      funext j
      simp [o.coord, h]
    exact ⟨1, by rw [map_one, Module.End.one_apply, e]⟩
  · exact ⟨dp D .neg i 1, by rw [dp_one_basis, source, ite_eq_left h]⟩

/-- When the reflection graph is connected every nonzero vector is cyclic. -/
theorem cyclic (a : Ω)
    (connected : ∀ p : Ω → Prop, p a → (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b)
    (v : (X).V) (hv : v ≠ 0) (y : (X).V) : ∃ r, (X).ρ r v = y := by
  let p := fun b => ∃ r, (X).ρ r v = B b
  have step (i : ι) (b : Ω) (hb : p b) : p (o.reflect i b) := by
    obtain ⟨r,hr⟩ := hb
    obtain ⟨s,hs⟩ := o.reflection_step D i b
    exact ⟨s * r, by rw [map_mul, Module.End.mul_apply, hr, hs]⟩
  obtain ⟨b,hb⟩ := o.generates_basis D v hv
  have top : p a := by
    apply connected (fun b => p b → p a) (fun h => h) _ b hb
    intro i c hc h
    exact hc (by simpa only [reflect_twice] using step i _ h)
  choose r hr using connected p top step
  exact ⟨∑ b, (B).repr y b • r b, by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hr]
    exact (B).sum_repr y⟩

/-- The specialized orbit module is simple at every admissible parameter. -/
theorem simple (a : Ω)
    (connected : ∀ p : Ω → Prop, p a → (∀ i b, p b → p (o.reflect i b)) → ∀ b, p b) :
    Simple X :=
  (X).simple_of_cyclic _ ((B).ne_zero a) (o.cyclic D a connected)

end QuantumGroup.MinusculeOrbit
end CatLib
