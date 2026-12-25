/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:49:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.DualNumbers
public import CatLib.CategoryTheory.Linear.ModuleObjects.FrobeniusForm

/-! # Regular self-duality for one square-zero direction and failure for two
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

open TrivSqZeroExt
open scoped DualNumber
namespace SquareZero
variable (k)

theorem dual_form (b a : k[ε]) :
    form (sndHom k k) b a = a.fst * b.snd + a.snd * b.fst := rfl

theorem dual_frobenius : IsFrobenius k k[ε] := by
  apply (frobenius_iff_form k _).mpr
  refine ⟨sndHom k k, ?_, ?_⟩
  · intro b c h
    have h₁ := DFunLike.congr_fun h (1 : k[ε])
    have h₂ := DFunLike.congr_fun h (ε : k[ε])
    simp [dual_form] at h₁ h₂
    exact TrivSqZeroExt.ext h₂ h₁
  · intro l
    refine ⟨(l ε, l 1), LinearMap.ext fun a => ?_⟩
    have e : a.fst • (1 : k[ε]) + a.snd • (ε : k[ε]) = a := by
      apply TrivSqZeroExt.ext <;> simp
    rw [dual_form]
    exact (by simpa [smul_eq_mul] using congrArg l e)

/-- The split algebra k[x,y]/(x,y)². -/
abbrev Plane := TrivSqZeroExt k (k × k)

def coordinates : (k × (k × k)) ≃ₗ[k] Plane k where
  toFun x := (x.1,x.2)
  invFun x := (x.fst,x.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

scoped instance finite : Module.Finite k (Plane k) := Module.Finite.equiv (coordinates k)
scoped instance projective : Module.Projective k (Plane k) :=
  Module.Projective.of_equiv (coordinates k)

theorem mul_radical (x : Plane k) (v : k × k) :
    x * inr v = x.fst • (inr v : Plane k) := by
  apply TrivSqZeroExt.ext <;> simp

theorem not_frobenius [Nontrivial k] : ¬ IsFrobenius k (Plane k) := by
  intro H
  obtain ⟨l, hl⟩ := (frobenius_iff_form k _).mp H
  have inj : Function.Injective (l.comp (inrHom k (k × k))) := by
    intro a b h
    change l (inr a) = l (inr b) at h
    suffices (inr a : Plane k) = inr b from congrArg snd this
    apply hl.1
    apply LinearMap.ext
    intro c
    rw [form_apply, form_apply, mul_radical, mul_radical, map_smul, map_smul, h]
  let f := l.comp (inrHom k (k × k))
  let a : k × k := (1,0)
  let b : k × k := (0,1)
  have h : f b • a = f a • b := inj (show f _ = f _ by rw [map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm])
  have h₁ : f b = 0 := by simpa [a, b] using congrArg Prod.fst h
  have hb : b = 0 := inj (show f _ = f _ by rw [map_zero, h₁])
  exact one_ne_zero (congrArg Prod.snd hb)

end SquareZero

end CatLib.ModuleObjects
