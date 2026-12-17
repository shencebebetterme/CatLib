/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:04:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildFaces
import Mathlib.Tactic.Abel

/-!
# Degree three and four Hochschild boundaries

The five terms in degree four have the signs and order of the pentagon
in §4.3 of Hexagon 2612.01644v2. The last face uses the pivotal rotation
of the initial block. No symmetry or braiding is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (B : C) [MonObj B]
    [Preadditive C] [MonoidalPreadditive C]

/-- Invariants of a left-associated four-slot word. -/
abbrev ChainsThree := 𝟙_ C ⟶ ((B ⊗ B) ⊗ B) ⊗ B

/-- Invariants of a left-associated five-slot word. -/
abbrev ChainsFour := 𝟙_ C ⟶ (((B ⊗ B) ⊗ B) ⊗ B) ⊗ B

/-- The alternating sum of the four faces on a degree-three invariant. -/
def b₃ (f : ChainsThree B) : 𝟙_ C ⟶ (B ⊗ B) ⊗ B :=
  f ≫ μ[B] ▷ B ▷ B - f ≫ right B B ▷ B + f ≫ right B (B ⊗ B) -
    cyclic B p (extend B (extend B μ[B])) f

/-- The alternating sum of the five faces on a degree-four invariant. -/
def b₄ (f : ChainsFour B) : ChainsThree B :=
  f ≫ μ[B] ▷ B ▷ B ▷ B - f ≫ right B B ▷ B ▷ B + f ≫ right B (B ⊗ B) ▷ B -
    f ≫ right B ((B ⊗ B) ⊗ B) + cyclic B p (extend B (extend B (extend B μ[B]))) f

omit [MonObj B] in
theorem cyclic_add {M : C} (l : B ⊗ M ⟶ M) (f g : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l (f + g) = cyclic B p l f + cyclic B p l g := by
  rw [cyclic, rotate_add, Preadditive.add_comp]
  rfl

omit [MonObj B] in
theorem cyclic_sub {M : C} (l : B ⊗ M ⟶ M) (f g : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l (f - g) = cyclic B p l f - cyclic B p l g := by
  rw [cyclic, rotate_sub, Preadditive.sub_comp]
  rfl

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
private theorem mul_right : μ[B] ▷ B ≫ μ[B] = right B B ≫ μ[B] := by
  rw [right, Category.assoc, MonObj.mul_assoc]

/-- The degree-three boundary takes values in degree-two cycles. -/
theorem b₂_b₃ (f : ChainsThree B) : b₂ p B (b₃ p B f) = 0 := by
  have hb (g : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :
      b₂ p B g = g ≫ μ[B] ▷ B - g ≫ right B B + cyclic B p (extend B μ[B]) g := by
    simp only [b₂, first, middle, last, right, cyclic, extend, Category.assoc]
  rw [hb]
  simp only [b₃, Preadditive.add_comp, Preadditive.sub_comp, cyclic_add, cyclic_sub]
  rw [cyclic_map B p (extend_map B (extend_mul B)),
    cyclic_map B p (extend_right B μ[B]), cyclic_cyclic B p (extend_assoc B (MonObj.mul_assoc B))]
  simp only [Category.assoc, right_map, right_assoc, ← comp_whiskerRight, mul_right]
  abel

/-- The five signed terms of the pentagon form a degree-three cycle. -/
theorem b₃_b₄ (f : ChainsFour B) : b₃ p B (b₄ p B f) = 0 := by
  simp only [b₃, b₄, Preadditive.add_comp, Preadditive.sub_comp, cyclic_add, cyclic_sub]
  rw [cyclic_map B p (extend_map B (extend_map B (extend_mul B))),
    cyclic_map B p (extend_map B (extend_right B μ[B])),
    cyclic_map B p (extend_right B (extend B μ[B])),
    cyclic_cyclic B p (extend_assoc B (extend_assoc B (MonObj.mul_assoc B)))]
  simp only [Category.assoc, right_map, right_assoc, ← comp_whiskerRight, mul_right]
  abel

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

omit [MonObj B] in
theorem cyclic_smul {M : C} (l : B ⊗ M ⟶ M) (r : k) (f : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l (r • f) = r • cyclic B p l f := by
  rw [cyclic, rotate_smul, Linear.smul_comp]
  rfl

/-- Degree-three boundary as a linear map. -/
def boundaryThree : ChainsThree B →ₗ[k] (𝟙_ C ⟶ (B ⊗ B) ⊗ B) where
  toFun := b₃ p B
  map_add' f g := by
    simp only [b₃, cyclic_add, Preadditive.add_comp]
    abel
  map_smul' r f := by
    simp only [b₃, cyclic_smul, Linear.smul_comp, RingHom.id_apply, smul_sub, smul_add]

/-- Degree-four boundary as a linear map. -/
def boundaryFour : ChainsFour B →ₗ[k] ChainsThree B where
  toFun := b₄ p B
  map_add' f g := by
    simp only [b₄, cyclic_add, Preadditive.add_comp]
    abel
  map_smul' r f := by
    simp only [b₄, cyclic_smul, Linear.smul_comp, RingHom.id_apply, smul_sub, smul_add]

theorem boundaryTwo_comp_boundaryThree :
    (boundaryTwo p B k).comp (boundaryThree p B k) = 0 :=
  LinearMap.ext (b₂_b₃ p B)

theorem boundaryThree_comp_boundaryFour :
    (boundaryThree p B k).comp (boundaryFour p B k) = 0 :=
  LinearMap.ext (b₃_b₄ p B)

end CatLib.Frobenius.Hochschild
