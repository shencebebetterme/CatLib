/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:33:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodDifferences

/-! # The subspace on which the pentagon holds -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


section
variable {τ σ N b} {z v : V} {X Y : Colored r w} {t : ℂ}

theorem Reads.zero (h : Reads τ σ N b 0 X Y t) : t = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rw [map_zero,map_zero]

theorem Reads.split (h : Reads τ σ N b (z+v) X Y t) :
    ∃ u u', Reads τ σ N b z X Y u ∧ Reads τ σ N b v X Y u' ∧ t = u+u' := by
  obtain ⟨p,g,hg,hg',rfl⟩ := h
  exact ⟨_,_,⟨p,g,hg,hg',rfl⟩,⟨p,g,hg,hg',rfl⟩,by rw [map_add,map_add]⟩

theorem Reads.scalar {c : ℂ} (h : Reads τ σ N b (c • z) X Y t) :
    ∃ u, Reads τ σ N b z X Y u ∧ t = c * u := by
  obtain ⟨p,g,hg,hg',rfl⟩ := h
  exact ⟨_,⟨p,g,hg,hg',rfl⟩,by rw [map_smul,map_smul,smul_eq_mul]⟩

end

variable (P Q R S T : Colored r w)

def checkSpace : Submodule ℂ V where
  carrier := {z | ∀ t0 t1 t2 t3 t4 : ℂ,
    Reads τ σ N b z P Q t0 →
    Reads τ σ N b z R Q t1 →
    Reads τ σ N b z R S t2 →
    Reads τ σ N b z T S t3 →
    Reads τ σ N b z T P t4 →
    t0 - t1 + t2 - t3 + t4 = 0}
  zero_mem' := by
    intro t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
    simp only [h0.zero,h1.zero,h2.zero,h3.zero,h4.zero,sub_zero,add_zero]
  add_mem' := by
    intro z v hz hv t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
    obtain ⟨_,_,x0,y0,rfl⟩ := h0.split
    obtain ⟨_,_,x1,y1,rfl⟩ := h1.split
    obtain ⟨_,_,x2,y2,rfl⟩ := h2.split
    obtain ⟨_,_,x3,y3,rfl⟩ := h3.split
    obtain ⟨_,_,x4,y4,rfl⟩ := h4.split
    have hx := hz _ _ _ _ _ x0 x1 x2 x3 x4
    have hy := hv _ _ _ _ _ y0 y1 y2 y3 y4
    linear_combination hx + hy
  smul_mem' := by
    intro c z hz t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
    obtain ⟨_,x0,rfl⟩ := h0.scalar
    obtain ⟨_,x1,rfl⟩ := h1.scalar
    obtain ⟨_,x2,rfl⟩ := h2.scalar
    obtain ⟨_,x3,rfl⟩ := h3.scalar
    obtain ⟨_,x4,rfl⟩ := h4.scalar
    rw [← mul_sub,← mul_add,← mul_sub,← mul_add,hz _ _ _ _ _ x0 x1 x2 x3 x4,mul_zero]

def commonDifferences : Submodule ℂ V :=
  differences σ P ⊓ differences σ Q ⊓ differences σ R ⊓ differences σ S ⊓ differences σ T

/-- All the averaged endpoint values cancel on the common differences. -/
theorem telescoping (hr : 0 < r) (hP : P^r = 1) (hQ : Q^r = 1)
    (hR : R^r = 1) (hS : S^r = 1) (hT : T^r = 1) :
    commonDifferences σ P Q R S T ≤ checkSpace τ σ N b P Q R S T := by
  rintro z ⟨⟨⟨⟨vP,vQ⟩,vR⟩,vS⟩,vT⟩ t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
  rw [h0.step hr hP hQ vP vQ,
    h1.step hr hR hQ vR vQ,
    h2.step hr hR hS vR vS,
    h3.step hr hT hS vT vS,
    h4.step hr hT hP vT vP]
  unfold stepValue
  abel

end CatLib.Frobenius.Disk
