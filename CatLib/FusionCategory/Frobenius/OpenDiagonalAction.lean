/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:24:08 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitActions
public import CatLib.FusionCategory.Frobenius.ExpandingAction
public import CatLib.FusionCategory.Frobenius.FanVariations

/-! # Interpolation of a diagonal representation on an open subgroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}


def axis (b : Basis I ℂ V) (τ : Representation ℂ G V) (i : I) (g : G) :=
  b.coord i (τ g (b i))

theorem on_axis {g : G} {i : I} {a : ℂ} (h : τ g (b i) = a • b i) :
    axis b τ i g = a := by simp [axis,h]

variable [TopologicalSpace G] [TopologicalSpace F] {q : G →ₜ* F}

structure Diagonal (κ : ℂ ≃+* PadicAlgCl ℓ) (q : G →ₜ* F)
    (τ : Representation ℂ G V) (b : Basis I ℂ V) : Prop where
  cont : PlaceContinuous κ.toRingHom τ
  eigen : ∀ g, q g = 1 → ∀ i, τ g (b i) = axis b τ i g • b i
  near : ∀ g, q g = 1 → ∀ i, Near κ (axis b τ i g)

theorem axis_cont (c : PlaceContinuous κ.toRingHom τ) (b : Basis I ℂ V) (i : I) :
    Continuous (fun g => κ (axis b τ i g)) :=
  c ((b.coord i).comp (LinearMap.applyₗ (b i)))

theorem Diagonal.character (h : Diagonal κ q τ b) (i : I) :
    LocalCharacter κ q (axis b τ i) where
  cont := axis_cont h.cont _ _
  near g e := h.near g e i
  law g a hg ha := on_axis (by
    rw [map_mul,End.mul_apply,h.eigen a ha i,map_smul,h.eigen g hg i,mul_smul,smul_comm])

open Association Sphere External
open External.Companion (incl)
variable {n r k : ℕ} {ρ : Representation ℂ (GroupOf r n) V}
    {σ : GroupOf r n →ₜ* GroupOf r n} {π : GroupOf r n →ₜ* F}

theorem Diagonal.column (d : Diagonal κ π ρ b) (e : ExpandsOver κ π σ k)
    (g : Ordered r n) (i : I) :
    ∃ u : Samples, Phase κ u ∧ ∀ j, translate σ ρ (k*j) g (b i) =
      u j • translate σ ρ (k*0) g (b i) := by
  let x := External.Companion.incl _ g
  refine ⟨_,e.shift _ (d.character i) x,fun j => ?_⟩
  rw [translate_apply,translate_apply,mul_zero,iterate_zero_apply]
  let y := x⁻¹ * σ^[k*j] x
  have h : π y = 1 := by
    dsimp only [y]
    rw [map_mul,map_inv,rewind_fix e.fixed,inv_mul_cancel]
  change ρ (σ^[k*j] x) (b i) = axis b ρ i y • ρ x (b i)
  rw [← map_smul,← d.eigen y h i,← End.mul_apply,← map_mul,mul_inv_cancel_left]

theorem Diagonal.family [Finite I] [Finite F] [FiniteDimensional ℂ V]
    (d : Diagonal κ π ρ b) (e : ExpandsOver κ π σ k) :
    ∃ A : Point κ → Representation ℂ (Ordered r n) V,
      VariesAction A ∧ (∀ j, A (atTime κ j) = translate σ ρ (k*j)) ∧
        ∀ χ, (range (A (atRoots κ χ))).Finite := by
  obtain ⟨A,h,t⟩ := interpolate b (fun j => translate σ ρ (k*j)) (d.column e)
  have := ordered_fg r n
  refine ⟨A,h,t,h.torsion (π.toMonoidHom.comp (External.Companion.incl _)) b ?_⟩
  intro g hg i
  refine ⟨_,e.kernel _ (d.character i) (External.Companion.incl _ g) hg,fun j => ?_⟩
  rw [t,translate_apply]
  exact d.eigen _ ((rewind_fix e.fixed _ _).trans hg) _

theorem Diagonal.fan [Finite I] [Finite F] [DiscreteTopology F] [FiniteDimensional ℂ V]
    (d : Diagonal κ π ρ b) (s : Surjective π)
    (a : WeightedOrdered r n) (hr : 0 < r) : FanDetection (discrete ρ) := by
  obtain ⟨_,_,_,_,_,t,h⟩ := expanding_action a hr κ s
  obtain ⟨A,v,m,w⟩ := d.family h
  obtain ⟨j,f⟩ := torsion_fan a hr v w
  rw [m] at f
  exact Classical.byContradiction fun bad => t.fan_iterate d.cont bad _ f

end CatLib.Frobenius.Growth.Torus
