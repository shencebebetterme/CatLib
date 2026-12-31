/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:44:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralNormalization

/-! # Separating the unit circle on an arbitrary complex system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

def diff (S : End ℂ V) := radial S - 1

def inside (S : End ℂ V) := LinearMap.ker (diff S)
def outside (S : End ℂ V) := LinearMap.range (diff S)

theorem parts (S : End ℂ V) (x : V) :
    ∃ k : inside S, ∃ w : outside S, k.val + w.val = x := by
  refine cases S (fun x => ∃ k : inside S, ∃ w : outside S, k.val + w.val = x) ?_
    ⟨0,0,zero_add _⟩ ?_ x
  · intro a v h
    have t : diff S v = ((‖a‖ : ℂ) - 1) • v := by
      rw [diff,LinearMap.sub_apply,radial_apply h,End.one_apply,sub_smul,one_smul]
    by_cases e : (‖a‖ : ℂ) - 1 = 0
    · have m : v ∈ inside S := by rw [inside,LinearMap.mem_ker,t,e,zero_smul]
      exact ⟨⟨v,m⟩,0,add_zero _⟩
    have m : v ∈ outside S :=
      ⟨((‖a‖ : ℂ)-1)⁻¹ • v,by rw [map_smul,t,inv_smul_smul₀ e]⟩
    exact ⟨0,⟨v,m⟩,zero_add _⟩
  rintro v w ⟨k,a,rfl⟩ ⟨l,b,rfl⟩
  exact ⟨k+l,a+b,show k.val+l.val+(a.val+b.val) = _ by abel⟩

theorem diff_commute (S : End ℂ V) : Commute (diff S) S :=
  (commute _ (Commute.refl S)).sub_left (Commute.one_left S)

def inner (S : End ℂ V) : End ℂ (inside S) :=
  S.restrict fun x hx => by
    change diff S (S x) = 0
    rw [← End.mul_apply,(diff_commute S).eq,End.mul_apply,
      show diff S x = 0 from hx,map_zero]

def outer (S : End ℂ V) : End ℂ (outside S) :=
  S.restrict fun x hx => by
    obtain ⟨v,rfl⟩ := hx
    exact ⟨S v,DFunLike.congr_fun (diff_commute S).eq v⟩

theorem inner_radial (S : End ℂ V) : radial (inner S) = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have h : radial S v.val = v.val := sub_eq_zero.mp (show diff S v.val = 0 from v.property)
  have e := natural (fun z => (‖z‖ : ℂ)) (inside S).subtype (S := inner S) (T := S)
    (fun _ => rfl) v
  exact e.symm.trans h

theorem outer_unit (h : IsUnit S) : IsUnit (outer S) := by
  have i : Injective (outer S) := fun _ _ e =>
    Subtype.ext (((End.isUnit_iff _).mp h).1 (congrArg Subtype.val e))
  exact (End.isUnit_iff _).mpr ⟨i,LinearMap.surjective_of_injective i⟩

theorem outer_diff (S : End ℂ V) : Surjective (diff (outer S)) := by
  intro v
  obtain ⟨x,hx⟩ := v.property
  obtain ⟨k,w,rfl⟩ := parts S x
  rw [map_add,show diff S k.val = 0 from k.property,zero_add] at hx
  refine ⟨w,Subtype.ext ?_⟩
  have e := natural (fun z => (‖z‖ : ℂ)) (outside S).subtype (S := outer S) (T := S)
    (fun _ => rfl) w
  have q : radial S w.val = (radial (outer S) w).val := e
  exact (congrArg (· - w.val) q.symm).trans hx

theorem disjoint_map (h : radial T = 1) (d : Surjective (diff S))
    (L : V →ₗ[ℂ] W) (e : ∀ x, T (L x) = L (S x)) : L = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := d y
  have a : radial T (L x) = L (radial S x) := natural _ L e x
  rw [diff,LinearMap.sub_apply,map_sub,← a,h,End.one_apply,End.one_apply,sub_self]
  rfl

end Spectrum

end CatLib.Frobenius.Growth
