/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:58:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointPeriods
public import CatLib.FusionCategory.Frobenius.TrianglePresentation
public import CatLib.RepresentationTheory.Chevalley
import Mathlib.Tactic.Module

/-! # Simultaneous projections respecting reversal of the two endpoints -/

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

theorem turnPair_exists (r : ℕ) : ∃ f : Ordered r 4 →* Ordered r 4,
    f (zero r) = one r ∧ f (one r) = zero r := by
  have h := (triangle_iff r _ _).mp ⟨MonoidHom.id (Ordered r 4),rfl,rfl⟩
  exact ((triangle_iff r (one r) (zero r)).mpr ⟨h.2.1,h.1,by
    rw [show one r * zero r = one r * (zero r * one r) * (one r)⁻¹ by group,
      conj_pow,third_period,mul_one,mul_inv_cancel]⟩)

def turnPair (r : ℕ) := (turnPair_exists r).choose

theorem turnPair_endpoints (r : ℕ) :
    turnPair r (zero r) = one r ∧ turnPair r (one r) = zero r :=
  (turnPair_exists r).choose_spec

theorem turnPair_surjective (r : ℕ) : Function.Surjective (turnPair r) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← generate,Subgroup.closure_le]
  rintro _ (rfl|rfl|he)
  · exact ⟨_,(turnPair_endpoints r).2⟩
  · exact ⟨_,(turnPair_endpoints r).1⟩
  · exact he.elim

def reversed (i : ι) : Representation ℂ (Ordered r 4) V := (σ i).comp (turnPair r)

theorem ss_reverse (i : ι) (s : (σ i).IsSemisimpleRepresentation) :
    (reversed σ i).IsSemisimpleRepresentation := by
  apply (RepresentationTheory.semisimple_iff_of_span_eq (σ i) (reversed σ i) ?_).mp s
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨h,rfl⟩ := turnPair_surjective r g
    exact ⟨h,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,rfl⟩

theorem ambiguity_reverse (i : ι) :
    (ambiguity (Rep.of (reversed σ i)) : Submodule ℂ V) = ambiguity (Rep.of (σ i)) := by
  change LinearMap.ker (σ i (turnPair r (zero r)) - 1) ⊔
    LinearMap.ker (σ i (turnPair r (one r)) - 1) =
    LinearMap.ker (σ i (zero r) - 1) ⊔ LinearMap.ker (σ i (one r) - 1)
  rw [(turnPair_endpoints r).1,(turnPair_endpoints r).2,sup_comm]

def doubled (p : ι × Bool) : Representation ℂ (Ordered r 4) V :=
  if p.2 then reversed σ p.1 else σ p.1

structure SymmetricJoint (P : ι → Module.End ℂ V) : Prop extends Joint σ P where
  exchange : ∀ (i j : ι) (u : Module.End ℂ V),
    (∀ x, u (σ i (zero r) x) = σ j (one r) (u x)) →
    (∀ x, u (σ i (one r) x) = σ j (zero r) (u x)) →
    ∀ x, P j (u x) = u (P i x)

theorem symmetric_joint [Finite ι] [FiniteDimensional ℂ V]
    (ss : ∀ i, (σ i).IsSemisimpleRepresentation) : ∃ P, SymmetricJoint σ P := by
  have h (p : ι × Bool) : (doubled σ p).IsSemisimpleRepresentation := by
    unfold doubled
    split
    · exact ss_reverse σ _ (ss _)
    · exact ss _
  obtain ⟨Q,H⟩ := joint (doubled σ) h
  let P (i : ι) := (2 : ℂ)⁻¹ • (Q (i,false) + Q (i,true))
  have avg (i x) : P i x = (2 : ℂ)⁻¹ • (Q (i,false) x + Q (i,true) x) := rfl
  refine ⟨P,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i x hx
    have he : x ∈ ambiguity (Rep.of (reversed σ i)) := by rwa [ambiguity_reverse]
    rw [avg,H.kill (i,false) x hx,H.kill (i,true) x he,add_zero,smul_zero]
  · intro i x
    have he : x - Q (i,true) x ∈ ambiguity (Rep.of (reversed σ i)) := H.diff (i,true) x
    rw [ambiguity_reverse] at he
    have hf : x - Q (i,false) x ∈ ambiguity (Rep.of (σ i)) := H.diff (i,false) x
    have e : x - P i x = (2 : ℂ)⁻¹ • ((x - Q (i,false) x) + (x - Q (i,true) x)) := by
      rw [avg]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hf he)
  · intro i j u hu x
    have h₀ := H.natural (i,false) (j,false) u hu x
    have h₁ := H.natural (i,true) (j,true) u (fun g => hu (turnPair r g)) x
    rw [avg,avg,h₀,h₁,map_smul,map_add]
  · intro i j u h₀ h₁ x
    have a : ∀ g y, u (σ i g y) = reversed σ j g (u y) := by
      apply by_endpoints
      · simpa only [reversed,MonoidHom.comp_apply,(turnPair_endpoints r).1] using h₀
      · simpa only [reversed,MonoidHom.comp_apply,(turnPair_endpoints r).2] using h₁
    have b : ∀ g y, u (reversed σ i g y) = σ j g (u y) := by
      apply by_endpoints
      · simpa only [reversed,MonoidHom.comp_apply,(turnPair_endpoints r).1] using h₁
      · simpa only [reversed,MonoidHom.comp_apply,(turnPair_endpoints r).2] using h₀
    rw [avg,avg,H.natural (i,true) (j,false) u b x,H.natural (i,false) (j,true) u a x,
      map_smul,map_add,add_comm (u _)]

end CatLib.Frobenius.Sphere.Four
