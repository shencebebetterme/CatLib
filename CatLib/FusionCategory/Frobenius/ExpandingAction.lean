/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:21:09 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.LogarithmicInduction
public import CatLib.FusionCategory.Frobenius.TorsionDetection
public import CatLib.FusionCategory.Frobenius.CloseActions

/-! # One arithmetic action for the characters on a cover

Induce to the permutation representation before choosing the prime
and the test. On a general coset the logarithm of the displacement
is a partial sum, so it yields a normalized phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Pencil
variable {ℓ r n p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    {q : GroupOf r n →ₜ* F} {σ : GroupOf r n →ₜ* GroupOf r n}
    {u : GroupOf r n → ℂ}


omit [DiscreteTopology F] [Finite F] in
theorem LocalCharacter.one (h : LocalCharacter κ q u) : u 1 = 1 := by
  apply mul_left_cancel₀ (h.near 1 (map_one q)).ne
  rw [← h.law 1 1 (map_one q) (map_one q),one_mul,mul_one]

structure ExpandsOver (κ : ℂ ≃+* PadicAlgCl ℓ) (q : GroupOf r n →ₜ* F)
    (σ : GroupOf r n →ₜ* GroupOf r n) (k : ℕ) : Prop where
  pos : 0 < k
  fixed : ∀ g, q (σ g) = q g
  kernel : ∀ u, LocalCharacter κ q u → ∀ g, q g = 1 →
    Expanding κ (fun j => u (σ^[k*j] g))
  shift : ∀ u, LocalCharacter κ q u → ∀ g,
    Phase κ (fun j => u (g⁻¹ * σ^[k*j] g))

theorem expands_of_kernel (s : Surjective q) (e : ∀ g, q (σ g) = q g)
    (hk : 0 < k) (d : KernelWeights κ (permutation q) σ k) :
    ExpandsOver κ q σ k := by
  have mem {g} (t : q g = 1) (i : ℕ) : q (σ^[i] g) = 1 := (rewind_fix e i g).trans t
  have sub (g) (i : ℕ) : q (g⁻¹ * σ^[i] g) = 1 := by
    rw [map_mul,map_inv,rewind_fix e,inv_mul_cancel]
  have read (u) (h : LocalCharacter κ q u) (g) (hg : q g = 1) :
      let a := fun j => coord κ (u (σ^[k*j] g))
      a ∈ positive κ ∧ PrimitiveSteps (κ := κ) a := by
    obtain ⟨b,r⟩ := h.induce s
    have f : permutation q g = 1 := (perm_eq (hg.trans (map_one q).symm)).trans (map_one _)
    have t := d b (LinearMap.proj 1) g f
    have l (j : ℕ) : (LinearMap.proj 1 : Dual ℂ (F → ℂ)) (adicCocycles.eval (σ^[k*j] g) b) =
        coord κ (u (σ^[k*j] g)) := r _ (mem hg _)
    dsimp only at t
    simp_rw [l] at t
    exact t
  refine ⟨hk,e,fun u h g hg => ⟨fun j => h.near _ (mem hg _),(read u h g hg).1⟩,
    fun u h g => ⟨fun j => h.near _ (sub g _),?_⟩⟩
  apply (read u h _ (sub g k)).2 (fun j => coord κ (u (g⁻¹ * σ^[k*j] g)))
  · simp only [mul_zero,iterate_zero_apply,inv_mul_cancel,h.one,coord_one]
  intro j
  have l (i) : σ^[i] (g⁻¹ * σ^[k] g) = (σ^[i] g)⁻¹ * σ^[i+k] g := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',ih,map_mul,map_inv,
        show i+1+k = i+k+1 by omega,iterate_succ_apply',iterate_succ_apply']
  have z : g⁻¹ * σ^[k*(j+1)] g = (g⁻¹ * σ^[k*j] g) * σ^[k*j] (g⁻¹ * σ^[k] g) := by
    rw [l,Nat.mul_succ]
    group
  rw [z,h.law _ _ (sub g _) (mem (sub g k) _),
    (h.near _ (sub g _)).add (h.near _ (mem (sub g k) _)),add_sub_cancel_left]

theorem expanding_action (a : WeightedOrdered r n) (hr : 0 < r)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (s : Surjective q) :
    ∃ (p : ℕ) (D : Chart Growth.first (GroupOf r n)) (f : FreePair)
      (σ : GroupOf r n →ₜ* GroupOf r n) (k : ℕ),
      Testing κ p r n D f σ ∧ ExpandsOver κ q σ k := by
  have c := perm_cont κ q
  obtain ⟨p,D,f,σ,t,v,l,u,e⟩ := a.close_action c q
  obtain ⟨k,hk,m⟩ := kernel_weights t hr v l c u (fun g => perm_eq (e g))
  exact ⟨p,D,f,σ,k,t,expands_of_kernel s e hk m⟩

end CatLib.Frobenius.Growth.Torus
