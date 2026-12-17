/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:41:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NaturalPeriod

/-! # Extending cohomological period representatives to a normalization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere.Four
open groupCohomology Boundary Representation Constituent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {r : ℕ} (A : Rep.{0} ℂ (Ordered r 4))


def Stable (K : Submodule ℂ A) : Prop :=
  ∀ f : IntertwiningMap A.ρ A.ρ, ∀ x ∈ K, f x ∈ K

theorem stable_ambiguity : Stable A (ambiguity A) := by
  have fixed (f : IntertwiningMap A.ρ A.ρ) (g) (v : A)
      (hv : v ∈ LinearMap.ker (A.ρ g - 1)) : f v ∈ LinearMap.ker (A.ρ g - 1) := by
    change A.ρ g (f v) - f v = 0
    rw [← f.isIntertwining,show A.ρ g v = v from sub_eq_zero.mp hv,sub_self]
  intro f x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,fixed f _ v hv,_,fixed f _ w hw,(map_add f _ _).symm⟩

variable {A} {K L : Submodule ℂ A}

theorem Stable.sup (hK : Stable A K) (hL : Stable A L) : Stable A (K ⊔ L) := by
  intro f x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hK f v hv,_,hL f w hw,(map_add f _ _).symm⟩

/-- An invariant complement to K containing a prescribed disjoint subspace. -/
theorem Stable.extend [FiniteDimensional ℂ A] (ss : A.ρ.IsSemisimpleRepresentation)
    (hK : Stable A K) (hL : Stable A L) (d : Disjoint L K) :
    ∃ S : Submodule ℂ A, L ≤ S ∧ Stable A S ∧ IsCompl S K := by
  obtain ⟨q,hq,hd,he⟩ := project_commutant ss _ (hK.sup hL)
  have stable : Stable A (LinearMap.range q) := by
    rintro f _ ⟨x,rfl⟩
    exact ⟨f x,he f x⟩
  refine ⟨L ⊔ LinearMap.range q,le_sup_left,hL.sup stable,?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨y,hy,v,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    have hv : q u ∈ K ⊔ L := by
      simpa only [add_sub_cancel_left] using
        (K ⊔ L).sub_mem (Submodule.mem_sup_left hk) (Submodule.mem_sup_right hy)
    have h0 : q u = 0 := by
      have h := hq _ (hd u)
      rw [map_sub,hq _ hv,sub_zero] at h
      exact h
    rw [h0,add_zero] at hk ⊢
    exact Submodule.disjoint_def.mp d y hy hk
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨k,hk,l,hl,h⟩ := Submodule.mem_sup.mp (hd x)
    exact Submodule.mem_sup.mpr ⟨l+q x,Submodule.mem_sup.mpr ⟨l,hl,_,⟨x,rfl⟩,rfl⟩,k,hk,by
      rw [show l+q x+k=k+l+q x by abel,h,sub_add_cancel]⟩

/-- Lift a linear system of interval representatives. The remaining
directions in the quotient need not be represented by any cocycle. -/
theorem normalize_range [FiniteDimensional ℂ A] (ss : A.ρ.IsSemisimpleRepresentation)
    (p : cocycles₁ A →ₗ[ℂ] A) (hs : Stable A (LinearMap.range p))
    (hd : ∀ b, gap A b - p b ∈ ambiguity A) (hz : ∀ b, p b ∈ ambiguity A → p b = 0) :
    ∃ N : Normalization A, ∀ b, N.period b = p b := by
  have dis : Disjoint (LinearMap.range p) (ambiguity A) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨b,rfl⟩
    exact hz b
  obtain ⟨S,hle,hS,h⟩ := (stable_ambiguity A).extend ss hs dis
  let q := S.projection (ambiguity A) h
  have diff (x : A) : x - q x ∈ ambiguity A := S.sub_projection_mem h x
  have nat (f : IntertwiningMap A.ρ A.ρ) (x : A) : q (f x) = f (q x) := by
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp h.disjoint
    · exact S.sub_mem (S.projection_apply_mem h _) (hS f _ (S.projection_apply_mem h _))
    · have d := (ambiguity A).sub_mem (stable_ambiguity A f _ (diff x)) (diff (f x))
      rwa [map_sub,sub_sub_sub_cancel_left] at d
  have kill (x : A) (hx : x ∈ ambiguity A) : q x = 0 :=
    (S.projection_apply_eq_zero_iff h).mpr hx
  refine ⟨⟨q,kill,diff,nat⟩,fun b => ?_⟩
  have e := kill _ (hd b)
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (S.projection_apply_left h ⟨_,hle ⟨b,rfl⟩⟩)

end CatLib.Frobenius.Sphere.Four
