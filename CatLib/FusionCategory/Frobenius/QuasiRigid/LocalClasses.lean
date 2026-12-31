/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:18:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueSpectrum
public import CatLib.FusionCategory.Frobenius.ResidueSpanning
public import CatLib.FusionCategory.Frobenius.ResidueQuotient

/-! # Parabolic classes with arbitrary local monodromy
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V} {D : Set B} {g : B}

namespace adicCocycles
variable {z w : adicCocycles κ α}

/-- A separate coboundary at one element. -/
def ExactAt (z : adicCocycles κ α) (g : B) : Prop :=
  ∃ v, eval g z = α g v - v

theorem exact_of_zero (h : eval g z = 0) : ExactAt z g :=
  ⟨0,by rw [h,map_zero,sub_zero]⟩

theorem ExactAt.zero (h : ExactAt z g) (e : α g = 1) : eval g z = 0 := by
  obtain ⟨v,h⟩ := h
  rw [h,e,End.one_apply,sub_self]

theorem ExactAt.add (a : ExactAt z g) (b : ExactAt w g) : ExactAt (z+w) g := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x+y,by rw [map_add,hx,hy,map_add]; abel⟩

theorem ExactAt.smul (a : ExactAt z g) (s : ℂ) : ExactAt (s • z) g := by
  obtain ⟨x,hx⟩ := a
  exact ⟨s • x,by rw [map_smul,hx,map_smul,smul_sub]⟩

theorem ExactAt.sub (a : ExactAt z g) (b : ExactAt w g) : ExactAt (z-w) g := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨x-y,?_⟩
  change eval g z - eval g w = _
  rw [hx,hy,map_sub]
  abel

theorem ExactAt.conjugate (h : ExactAt z g) (b : B) : ExactAt z (b*g*b⁻¹) := by
  obtain ⟨v,h⟩ := h
  have e := law z b⁻¹ b
  rw [inv_mul_cancel,eval_one] at e
  have u := eq_neg_of_add_eq_zero_left e.symm
  refine ⟨α b v - eval b z,?_⟩
  simp only [law,h,map_mul,End.mul_apply,map_sub,α.inv_self_apply,u,map_neg]
  abel

def localCocycles (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) :
    Submodule ℂ (adicCocycles κ α) where
  carrier := {z | ∀ g ∈ D, ExactAt z g}
  zero_mem' _ _ := exact_of_zero (map_zero _)
  add_mem' h k g m := (h g m).add (k g m)
  smul_mem' a _ h g m := (h g m).smul a

def localClasses (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) :
    Submodule ℂ (adicH1 κ α) :=
  (localCocycles κ α D).map (mkClass κ α)

theorem mk_local : mkClass κ α z ∈ localClasses κ α D ↔
    ∀ g ∈ D, ExactAt z g := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨y,h,e⟩ g m
  obtain ⟨v,hv⟩ := representatives e.symm
  obtain ⟨u,hu⟩ := h g m
  exact ⟨u+v,by rw [hv,hu,map_add]; abel⟩

end adicCocycles

end CatLib.Frobenius.External.Companion
