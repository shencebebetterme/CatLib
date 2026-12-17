/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:42:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteRestriction
public import CatLib.RepresentationTheory.NormalInvariants

/-! # Detecting degree-one classes on the two slices of a product

Take an invariant complement to the vectors fixed by the first
factor. The defect of a primitive for the first factor, evaluated
on the second factor, is fixed by the first. Choosing the primitive
to agree with the other one on the fixed summand kills this defect.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G H K : Type} [Group G] [Group H] [Group K]
    {A : Rep.{0} ℂ G}

open CatLib.RepresentationTheory

def defect (b : cocycles₁ A) (x : A) (g : G) : A := A.ρ g x - x - b g

theorem defect_mul (b : cocycles₁ A) (x : A) (g h : G) :
    defect b x (g*h) = A.ρ g (defect b x h) + defect b x g := by
  unfold defect
  rw [(mem_cocycles₁_iff b).mp b.2,map_mul,Module.End.mul_apply,map_sub,map_sub]
  abel

theorem defect_fixed (b : cocycles₁ A) (x : A) {g h : G} (hc : g * h = h * g)
    (hg : A.ρ g x - x = b g) : A.ρ g (defect b x h) = defect b x h := by
  have hz : defect b x g = 0 := sub_eq_zero.mpr hg
  have e := defect_mul b x g h
  rw [hc,defect_mul,hz,map_zero,zero_add,add_zero] at e
  exact e.symm

variable {B : Rep.{0} ℂ (H × K)}

theorem product_vanishing (b : cocycles₁ B) (ss : B.ρ.IsSemisimpleRepresentation)
    (hl : TrivialAlong b (MonoidHom.inl H K)) (hr : TrivialAlong b (MonoidHom.inr H K)) :
    H1π B b = 0 := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  let N := (MonoidHom.snd H K).ker
  let U := normalInvariants B.ρ N
  obtain ⟨W,hw⟩ := exists_isCompl U
  have ht : y-x ∈ U ⊔ W := by rw [hw.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp
    (show y-x ∈ U.toSubmodule ⊔ W.toSubmodule from ht)
  let z := x + u
  have hz (a : H) : B.ρ (a,1) z - z = b (a,1) := by
    have he : B.ρ (a,1) u = u :=
      (mem_normalInvariants B.ρ N u).mp hu ⟨(a,1),MonoidHom.mem_ker.mpr rfl⟩
    unfold z
    rw [map_add,he,add_sub_add_right_eq_sub]
    exact hx a
  have ht' (c : K) : B.ρ (1,c) z - z = b (1,c) := by
    have fixed : defect b z (1,c) ∈ U := by
      apply (mem_normalInvariants B.ρ N _).mpr
      rintro ⟨⟨a,d⟩,hd⟩
      change d = 1 at hd
      subst d
      exact defect_fixed b z (g := (a,1)) (by simp) (hz a)
    have other : defect b z (1,c) ∈ W := by
      have ey : y = z + v := by
        unfold z
        rw [add_assoc,e,add_sub_cancel]
      have hc : B.ρ (1,c) y - y = b (1,c) := hy c
      rw [ey,map_add] at hc
      have diff : defect b z (1,c) = v - B.ρ (1,c) v := by
        unfold defect
        rw [← hc]
        abel
      rw [diff]
      exact W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule _ hv)
    have h : defect b z (1,c) ∈ U ⊓ W := ⟨fixed,other⟩
    rw [hw.inf_eq_bot] at h
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp h)
  refine (H1π_eq_zero_iff b).mpr ⟨z,funext ?_⟩
  rintro ⟨a,c⟩
  have h : (a,1) * (1,c) ∈ TwistQuotient.fixesNegative b z :=
    Subgroup.mul_mem _ (hz a) (ht' c)
  simp only [Prod.mk_mul_mk,mul_one,one_mul] at h
  exact h

theorem product_slices (b : cocycles₁ A) (f : H × K →* G)
    (ss : (pull A f).ρ.IsSemisimpleRepresentation)
    (hl : TrivialAlong b (f.comp (MonoidHom.inl H K)))
    (hr : TrivialAlong b (f.comp (MonoidHom.inr H K))) : TrivialAlong b f :=
  (trivialAlong_iff b f).mpr (product_vanishing (restrict b f) ss hl hr)

end CatLib.Frobenius.Boundary
