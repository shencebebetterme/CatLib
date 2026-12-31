/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:20:25 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.KernelWeights

/-! # Inducing logarithms from the kernel of a finite quotient

A section equal to one over the identity lets us recover the original
logarithm in the identity coordinate of a permutation cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Pencil
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] [TopologicalSpace F] [DiscreteTopology F]
    {q : G →ₜ* F} {u : G → ℂ}

structure LocalCharacter (κ : ℂ ≃+* PadicAlgCl ℓ) (q : G →ₜ* F) (u : G → ℂ) : Prop where
  cont : Continuous (fun g => κ (u g))
  near : ∀ g, q g = 1 → Near κ (u g)
  law : ∀ g h, q g = 1 → q h = 1 → u (g*h) = u g * u h

def permutation (q : G →ₜ* F) : Representation ℂ G (F → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x => x * q g)
  map_one' := LinearMap.ext fun v => funext fun x =>
    congrArg v (show x*q 1 = x by rw [map_one,mul_one])
  map_mul' g h := LinearMap.ext fun v => funext fun x =>
    congrArg v (show x*q (g*h) = x*q g*q h by rw [map_mul,mul_assoc])

omit [IsTopologicalGroup G] [DiscreteTopology F] in
theorem perm_eq {g h : G} (e : q g = q h) : permutation q g = permutation q h :=
  LinearMap.ext fun v => funext fun x => congrArg v (congrArg (x * ·) e)

omit [IsTopologicalGroup G] in
theorem perm_cont (κ : ℂ ≃+* PadicAlgCl ℓ) (q : G →ₜ* F) :
    PlaceContinuous κ.toRingHom (permutation q) := by
  intro l
  exact (continuous_of_discreteTopology
    (f := fun y : F => κ (l (LinearMap.funLeft ℂ ℂ (fun x => x*y))))).comp q.continuous

omit [IsTopologicalGroup G] [DiscreteTopology F] in
theorem section_one (s : Surjective q) :
    ∃ v : F → G, v 1 = 1 ∧ ∀ a, q (v a) = a := by
  choose v t using s
  refine ⟨fun a => if a = 1 then 1 else v a,ite_eq_left rfl,fun a => ?_⟩
  dsimp only
  split
  · subst a; exact map_one _
  · exact t a

theorem LocalCharacter.induce [Finite F] (h : LocalCharacter κ q u) (s : Surjective q) :
    ∃ b : adicCocycles κ.toRingHom (permutation q),
      ∀ g, q g = 1 → adicCocycles.eval g b 1 = coord κ (u g) := by
  obtain ⟨v,o,m⟩ := section_one s
  let d (g : G) (x : F) := v x * g * (v (x*q g))⁻¹
  have ker (g x) : q (d g x) = 1 := by simp only [d,map_mul,m,map_inv,mul_inv_cancel]
  have a (g k x) : d (g*k) x = d g x * d k (x*q g) := by
    dsimp only [d]
    rw [map_mul,← mul_assoc x]
    group
  let b (g : G) (x : F) := coord κ (u (d g x))
  have t (g k : G) : b (g*k) = permutation q g (b k) + b g := by
    funext x
    change coord κ (u (d (g*k) x)) = b k (x*q g) + b g x
    rw [a,h.law _ _ (ker _ _) (ker _ _),(h.near _ (ker _ _)).add (h.near _ (ker _ _)),add_comm]
  have c : PlaceContinuous κ.toRingHom b := by
    apply PlaceContinuous.of_tests (fun i : F => LinearMap.proj i) (fun z h => funext h)
    intro i
    have cv : Continuous v := continuous_of_discreteTopology
    have cd : Continuous (fun g => d g i) :=
      (continuous_const.mul continuous_id).mul ((cv.comp (continuous_const.mul q.continuous)).inv)
    change Continuous (fun g => κ (coord κ (u (d g i))))
    simp_rw [coord_κ]
    exact Principal.cont (f := fun g => κ (u (d g i))) (fun g => h.near _ (ker _ _))
      (h.cont.comp cd)
  refine ⟨⟨⟨b,(groupCohomology.mem_cocycles₁_iff _).mpr t⟩,c⟩,fun g hg => ?_⟩
  change coord κ (u (d g 1)) = _
  simp only [d,hg,one_mul,o,inv_one,mul_one]

end CatLib.Frobenius.Growth.Torus
