/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:22:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutGroup
public import CatLib.FusionCategory.Frobenius.BlockAlignment

/-! # Recording the endpoint twists during transport of a word tensor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}

open Sphere

abbrev chord (i j : ℕ) : Family := fun N => (Cuts.between N i j).val
abbrev middlePair (m l j : ℕ) : Family := fun N => twist (strand N) j (l+m)
abbrev firstPair (n m l j : ℕ) : Family := fun N => twist (strand N) (j+l) (m+n)

def Links (u : Fin n → I) (v : Fin m → I) (X Y L R : Family)
    (f : word F u ⟶ word F v) : Prop :=
  ∃ γ : Family, Motion F u v γ f ∧
    sphereMap n (γ n * X n) = sphereMap n (L n * γ n) ∧
    sphereMap n (γ n * Y n) = sphereMap n (R n * γ n)

variable {F} {u : Fin n → I} {v : Fin m → I} {w : Fin l → I}
    {X Y L R : Family} {f : word F u ⟶ word F v}

theorem Motion.links (h : Motion F u v (fun _ => 1) f) (hl : X n = L n) (hr : Y n = R n) :
    Links F u v X Y L R f :=
  ⟨_,h,by simp [hl],by simp [hr]⟩

theorem Links.after {z : Fin m → I} (h : Links F u v X Y L R f) (g : GroupOn m)
    (hg : z ∘ endpointPerm _ g = v) (hl : Commute (L m) g) (hr : Commute (R m) g) :
    Links F u z X Y L R (f ≫ block F v z g) := by
  obtain ⟨γ,hγ,ha,hb⟩ := h
  cases hγ with
  | mk he =>
    let b : Family := fun k => if h : k = n then h.symm ▸ g else 1
    have eb : b n = g := by simp [b]
    rw [← block_mul _ _ _ _ _ _ he,← eb]
    refine ⟨fun k => b k * γ k,.mk ?_,?_,?_⟩
    · rw [eb,map_mul]
      exact (congrArg (· ∘ endpointPerm _ (γ n)) hg).trans he
    · dsimp only
      rw [eb,mul_assoc,map_mul,ha,← map_mul,← mul_assoc,hl.symm.eq,mul_assoc]
    · dsimp only
      rw [eb,mul_assoc,map_mul,hb,← map_mul,← mul_assoc,hr.symm.eq,mul_assoc]

theorem Motion.reverse_id (h : Motion F u v (fun _ => 1) f) :
    ∃ g, Motion F v u (fun _ => 1) g ∧ f ≫ g = 𝟙 _ := by
  cases h with
  | mk he =>
    simp only [map_one,Equiv.Perm.coe_one,Function.comp_id] at he
    subst u
    exact ⟨_,Motion.id F _ _ rfl,by simp [block,move]⟩

end CatLib.Frobenius.Disk
