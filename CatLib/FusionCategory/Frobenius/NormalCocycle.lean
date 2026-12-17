/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:21:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Parabolic

/-! # Extending an equivariant additive map from a finite-index kernel

If f is additive on N and transforms by the ambient action under
conjugation, average f(g s(x) s(gx)⁻¹) over the finite quotient.
The resulting cocycle restricts exactly to f on N.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G Q : Type} [Group G] [Group Q]

theorem extend_normal [Finite Q] (q : G →* Q) (onto : Function.Surjective q)
    (A : Rep.{0} ℂ G) (f : G → A)
    (add : ∀ x ∈ q.ker, ∀ y ∈ q.ker, f (x*y) = f x + f y)
    (conj : ∀ g x, x ∈ q.ker → f (g*x*g⁻¹) = A.ρ g (f x)) :
    ∃ b : cocycles₁ A, ∀ x ∈ q.ker, b x = f x := by
  let := Fintype.ofFinite Q
  choose s hs using onto
  let k (g : G) (x : Q) := g * s x * (s (q g * x))⁻¹
  have mem (g x) : k g x ∈ q.ker := by
    rw [MonoidHom.mem_ker]
    simp only [k,map_mul,map_inv,hs,mul_inv_cancel]
  let n : ℂ := Fintype.card Q
  let b (g : G) := n⁻¹ • ∑ x, f (k g x)
  refine ⟨⟨b,(mem_cocycles₁_iff _).mpr ?_⟩,?_⟩
  · intro g h
    have step (x : Q) : f (k (g*h) x) = A.ρ g (f (k h x)) + f (k g (q h*x)) := by
      have eq : k (g*h) x = (g * k h x * g⁻¹) * k g (q h*x) := by
        unfold k
        rw [map_mul,mul_assoc (q g)]
        group
      rw [eq,add _ ((inferInstance : q.ker.Normal).conj_mem _ (mem _ _) _) _ (mem _ _),conj _ _ (mem _ _)]
    unfold b
    simp only [step,Finset.sum_add_distrib,← map_sum,
      show (∑ x, f (k g (q h * x))) = ∑ x, f (k g x) from
        Equiv.sum_comp (Equiv.mulLeft (q h)) (fun x => f (k g x)),
      smul_add,map_smul,add_comm]
  · intro x hx
    change b x = f x
    have id (i : Q) : k x i = x := by
      unfold k
      rw [MonoidHom.mem_ker.mp hx,one_mul,mul_inv_cancel_right]
    unfold b
    simp only [id,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : n ≠ 0) _

end CatLib.Frobenius.External
