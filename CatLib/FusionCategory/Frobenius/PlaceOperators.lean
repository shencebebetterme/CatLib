/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:34:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceCoordinates

/-! # Coefficients of operators and their affine actions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {L : Type} [NormedField L] {κ : ℂ →+* L}

private def evalTest (i : V × Dual ℂ W) : Dual ℂ (V →ₗ[ℂ] W) :=
  i.2.comp (LinearMap.applyₗ i.1)

private theorem eval_separates (T : V →ₗ[ℂ] W) (h : ∀ i, evalTest i T = 0) : T = 0 := by
  apply LinearMap.ext
  intro v
  change T v = 0
  by_contra e
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ e
  exact zero_ne_one ((h (v,f)).symm.trans hf)

theorem PlaceBounded.operator [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {u : X → V →ₗ[ℂ] W} (h : ∀ v, PlaceBounded κ (fun x => u x v)) : PlaceBounded κ u :=
  PlaceBounded.of_tests evalTest eval_separates (fun i => h i.1 i.2)

theorem PlaceBounded.add {u v : X → W} (hu : PlaceBounded κ u) (hv : PlaceBounded κ v) :
    PlaceBounded κ (fun x => u x + v x) := by
  intro f
  obtain ⟨C,hC⟩ := hu f
  obtain ⟨D,hD⟩ := hv f
  exact ⟨C+D,fun x => by
    rw [map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem PlaceBounded.const (w : W) : PlaceBounded κ (fun _ : X => w) :=
  fun f => ⟨‖κ (f w)‖,fun _ => le_rfl⟩

variable [TopologicalSpace X]

theorem PlaceContinuous.operator [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {u : X → V →ₗ[ℂ] W} (h : ∀ v, PlaceContinuous κ (fun x => u x v)) : PlaceContinuous κ u :=
  PlaceContinuous.of_tests evalTest eval_separates (fun i => h i.1 i.2)

theorem PlaceContinuous.const (w : W) : PlaceContinuous κ (fun _ : X => w) :=
  fun _ => continuous_const

theorem PlaceContinuous.add {u v : X → W} (hu : PlaceContinuous κ u)
    (hv : PlaceContinuous κ v) : PlaceContinuous κ (fun x => u x + v x) := by
  intro f
  simp only [map_add]
  exact (hu f).add (hv f)

theorem PlaceContinuous.sub {u v : X → W} (hu : PlaceContinuous κ u)
    (hv : PlaceContinuous κ v) : PlaceContinuous κ (fun x => u x - v x) := by
  intro f
  simp only [map_sub]
  exact (hu f).sub (hv f)

theorem PlaceContinuous.apply [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {u : X → V →ₗ[ℂ] W} {v : X → V} (hu : PlaceContinuous κ u) (hv : PlaceContinuous κ v) :
    PlaceContinuous κ (fun x => u x (v x)) := hu.bilinear hv LinearMap.id

theorem PlaceContinuous.dense_ext {u v : X → W} (hu : PlaceContinuous κ u)
    (hv : PlaceContinuous κ v) {s : Y → X} (d : DenseRange s)
    (h : ∀ y, u (s y) = v (s y)) (x : X) : u x = v x := by
  by_contra e
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr e)
  have E : f (u x) = f (v x) :=
    κ.injective (congrFun (d.equalizer (hu f) (hv f)
      (funext fun y => congrArg (fun w => κ (f w)) (h y))) x)
  rw [map_sub,E,sub_self] at hf
  exact zero_ne_one hf

theorem PlaceContinuous.linHom [Group X] [ContinuousInv X] [FiniteDimensional ℂ V]
    {σ : Representation ℂ X V} (h : PlaceContinuous κ σ) :
    PlaceContinuous κ (σ.linHom σ) := by
  apply PlaceContinuous.operator
  intro T
  exact (h.mul (.const T)).mul (h.comp continuous_inv)

open Set in
theorem PlaceContinuous.closed_equal {u v : X → V}
    (hu : PlaceContinuous κ u) (hv : PlaceContinuous κ v) :
    IsClosed {x | u x = v x} := by
  have e : {x | u x = v x} = ⋂ f : Dual ℂ V, {x | κ (f (u x)) = κ (f (v x))} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq]
    refine ⟨fun h f => by rw [h],fun h => ?_⟩
    by_contra ne
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
    rw [map_sub,κ.injective (h f),sub_self] at hf
    exact zero_ne_one hf
  rw [e]
  exact isClosed_iInter fun f => isClosed_eq (hu f) (hv f)

end CatLib.Frobenius.External.Companion
