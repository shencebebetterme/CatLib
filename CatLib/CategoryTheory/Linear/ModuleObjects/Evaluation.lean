/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:45:44 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Resolution

/-! # The copower by a finite dual as a power
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [AddCommGroup K] [Module k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

namespace DualFamily
variable (p : DualFamily k K)

/-- Dualize a finite projective presentation. -/
def dual : DualFamily k (K →ₗ[k] k) where
  n := p.n
  vector := p.coord
  coord i := LinearMap.applyₗ (p.vector i)
  total l := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, smul_eq_mul]
    simpa only [smul_eq_mul, mul_comm] using p.sum l v

variable [HasFiniteBiproducts C] [HasCokernels C] {X Y Z : C}

/-- Evaluation in the power by K. -/
def ev (X : C) : K →ₗ[k] (p.dual.obj X ⟶ X) where
  toFun v := p.dual.π X (LinearMap.applyₗ v)
  map_add' a b := by
    apply p.dual.hom_ext
    intro l
    rw [Preadditive.comp_add, ι_π, ι_π, ι_π]
    simp [add_smul]
  map_smul' a b := by
    apply p.dual.hom_ext
    intro l
    rw [Linear.comp_smul, ι_π, ι_π]
    simp [mul_smul]

@[reassoc] theorem ι_ev (X : C) (l : K →ₗ[k] k) (a : K) :
    p.dual.ι X l ≫ p.ev X a = l a • 𝟙 X := p.dual.ι_π _ _ _

@[reassoc] theorem map_ev (f : X ⟶ Y) (a : K) :
    p.dual.map f ≫ p.ev Y a = p.ev X a ≫ f := p.dual.map_π _ _

theorem ev_ext {f g : X ⟶ p.dual.obj Y}
    (h : ∀ a, f ≫ p.ev Y a = g ≫ p.ev Y a) : f = g := by
  have e : ∑ i, p.ev Y (p.vector i) ≫ p.dual.ι Y (p.coord i) = 𝟙 _ := p.dual.resolution Y
  rw [← comp_id f, ← comp_id g, ← e, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [← assoc, h]

def collect (f : K →ₗ[k] (X ⟶ Y)) : X ⟶ p.dual.obj Y :=
  ∑ i, f (p.vector i) ≫ p.dual.ι Y (p.coord i)

@[reassoc] theorem collect_ev (f : K →ₗ[k] (X ⟶ Y)) (a : K) :
    p.collect f ≫ p.ev Y a = f a := by
  simp only [collect, Preadditive.sum_comp, assoc, ι_ev, Linear.comp_smul, comp_id]
  exact p.sum f a
end DualFamily

end CatLib.ModuleObjects
