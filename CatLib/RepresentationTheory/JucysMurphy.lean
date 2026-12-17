/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:05:34 +08:00
-/
module

public import CatLib.RepresentationTheory.JucysIntegral
public import Mathlib.Algebra.BigOperators.Fin

/-! # Integrality of Jucys–Murphy eigenvalues

The distinguished letter is zero. Twice the sum of its transpositions,
plus the identity, is the difference of the ordered transposition sums
for the whole alphabet and for its complement. Those two class operators
commute and have rational spectrum. Integrality over ℤ follows directly
from the group ring, without a branching rule.
-/

@[expose] public section
noncomputable section
namespace CatLib.JucysMurphy
open Module End Equiv
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (ρ : Representation k (Perm (Fin (n+1))) V)

def operator : Module.End k V := ∑ i : Fin n, ρ (swap 0 i.succ)

private def ordered {m : ℕ} (l : Fin m → Fin (n+1)) : Module.End k V :=
  ∑ p : Fin m × Fin m, ρ (swap (l p.1) (l p.2))

private theorem commute_ordered {m : ℕ} (l : Fin m → Fin (n+1))
    (g : Perm (Fin (n+1))) (s : Perm (Fin m)) (hs : ∀ i, g (l i) = l (s i)) :
    Commute (ordered ρ l) (ρ g) := by
  unfold Commute SemiconjBy ordered
  rw [Finset.sum_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (s.prodCongr s)
  intro p
  rw [← map_mul,← map_mul,mul_swap_eq_swap_mul,hs,hs]
  rfl

private theorem diff :
    ordered ρ id - ordered ρ Fin.succ = operator ρ + operator ρ + 1 := by
  simp only [ordered,Fintype.sum_prod_type,Fin.sum_univ_succ,id_eq,swap_self,show Equiv.refl (Fin (n+1)) = 1 from rfl,map_one,
    Finset.sum_add_distrib,operator]
  simp_rw [swap_comm (0 : Fin (n+1))]
  abel

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k V]

private theorem rat_ordered {m : ℕ} (l : Fin m → Fin (n+1)) (inj : Function.Injective l)
    {z : k} (h : (ordered ρ l).HasEigenvalue z) : ∃ a : ℚ, (a:k) = z := by
  refine rational_of_commuting_sum (fun p : Fin m × Fin m => ρ (swap (l p.1) (l p.2))) ?_ ?_ h
  · intro p v
    rw [← Module.End.mul_apply,← map_mul,swap_mul_self,map_one,Module.End.one_apply]
  · intro p
    apply commute_ordered ρ l _ (swap p.1 p.2)
    intro i
    exact (Function.Injective.map_swap inj p.1 p.2 i).symm

theorem eigenvalue_int {z : k} (h : (operator ρ).HasEigenvalue z) :
    ∃ a : ℤ, (a:k) = z := by
  apply int_of_rat (integral_eigenvalue
    (integral_group_sum ρ (fun i : Fin n => swap 0 i.succ)) h)
  have central : Commute (ordered ρ id) (ordered ρ Fin.succ) := by
    unfold ordered
    apply Commute.sum_right
    intro p _
    exact commute_ordered ρ id _ (swap p.1.succ p.2.succ) fun _ => rfl
  have hd : (ordered ρ id - ordered ρ Fin.succ).HasEigenvalue (z + z + 1) := by
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    refine (Submodule.ne_bot_iff _).mpr ⟨v,mem_eigenspace_iff.mpr ?_,hv.2⟩
    rw [diff,LinearMap.add_apply,LinearMap.add_apply,hv.apply_eq_smul,Module.End.one_apply,
      add_smul,add_smul,one_smul]
  obtain ⟨a,ha,hb⟩ := eigenvalue_difference central hd
  obtain ⟨p,hp⟩ := rat_ordered ρ id Function.injective_id ha
  obtain ⟨q,hq⟩ := rat_ordered ρ Fin.succ (Fin.succ_injective n) hb
  refine ⟨(p - q - 1)/2,?_⟩
  push_cast
  rw [hp,hq]
  ring

end CatLib.JucysMurphy
