/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelQuotient

/-! # Framings transported through the doubling construction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

variable {G : Type} [Group G] {s : ℕ → G}
variable {z : Fin n} {a b : Equiv.Perm (Fin n × G)} {x : G}

theorem Reads.one (z : Fin n) : Reads z (1 : Equiv.Perm (Fin n × G)) 1 :=
  fun _ => Prod.ext rfl (one_mul _).symm

theorem Reads.pow (u : Reads z a x) (d : ℕ) : Reads z (a ^ d) (x ^ d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero]; exact Reads.one _
  | succ d ih => rw [pow_succ,pow_succ]; exact ih.mul u

/-- A permutation which at each position only turns the doubled pair. -/
def framings (s : ℕ → G) (n : ℕ) : Subgroup (Equiv.Perm (Fin n × G)) where
  carrier := {a | ∀ z, ∃ l : ℤ, Reads z a (s z ^ l)}
  one_mem' z := ⟨0,by rw [zpow_zero]; exact Reads.one z⟩
  mul_mem' := by
    intro a b u v z
    obtain ⟨p,h⟩ := u z
    obtain ⟨q,k⟩ := v z
    exact ⟨p+q,by rw [zpow_add]; exact h.mul k⟩
  inv_mem' := by
    intro a u z
    obtain ⟨p,h⟩ := u z
    exact ⟨-p,by rw [zpow_neg]; exact h.inv⟩

def shifted (hi : i+1 < n) (z : Fin n) : Fin n :=
  ⟨pos i z,pos_lt hi z.isLt⟩

theorem shifted_twice (hi : i+1 < n) (z : Fin n) :
    shifted hi (shifted hi z) = z := Fin.ext (pos_pos _ _)

theorem slides (h : Artin s (n+1)) (hi : i+1 < n) (z : Fin n) :
    SemiconjBy (move s i z) (s z) (s (shifted hi z)) := by
  unfold SemiconjBy
  change _ = s (pos i z) * _
  by_cases l : z.val < i
  · rw [move,ite_eq_left l,pos,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (h.far _ _ (by omega) (by omega)).symm.eq
  by_cases t : z.val = i
  · rw [t,move,ite_eq_right (lt_irrefl _),ite_eq_left rfl,pos,ite_eq_left rfl,← mul_assoc]
    exact h.near i (by omega)
  by_cases u : z.val = i+1
  · rw [u,move,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,pos,
      ite_eq_right (by omega),ite_eq_left rfl,← mul_assoc]
    exact (h.near i (by omega)).symm
  rw [move,ite_eq_right l,ite_eq_right t,ite_eq_right u,pos,ite_eq_right t,ite_eq_right u]
  exact (h.far _ _ (by omega) (by omega)).eq

theorem turn_iff (h : Artin s (n+1)) (hi : i+1 < n) (z : Fin n) (l : ℤ) :
    Reads z a (s z ^ l) ↔ Reads (shifted hi z)
      (step s n i * a * (step s n i)⁻¹) (s (shifted hi z) ^ l) := by
  let t := move s i z
  let b := step s n i
  have e (g : G) : b (z,g) = (shifted hi z,t*g) := Double.apply hi _ _
  have c (g : G) : b (z,(s z ^ l)*g) =
      (shifted hi z,(s (shifted hi z) ^ l)*(t*g)) := by
    rw [e,← mul_assoc,(slides h hi z).zpow_right l |>.eq,mul_assoc]
  have eq (g : G) : (b*a*b⁻¹) (shifted hi z,t*g) = b (a (z,g)) := by
    rw [← e,← Equiv.Perm.mul_apply,inv_mul_cancel_right,Equiv.Perm.mul_apply]
  constructor
  · intro p g
    obtain ⟨k,rfl⟩ : ∃ k, g = t*k := ⟨t⁻¹*g,(mul_inv_cancel_left _ _).symm⟩
    rw [eq,p k,c]
  intro p g
  apply b.injective
  rw [← eq,c]
  exact p _

theorem normalizes (h : Artin s (n+1)) (hi : i+1 < n) :
    step s n i ∈ Subgroup.normalizer (framings s n) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · intro p z
    obtain ⟨l,k⟩ := p (shifted hi z)
    have j := (turn_iff h hi _ l).mp k
    rw [shifted_twice] at j
    exact ⟨l,j⟩
  intro p z
  obtain ⟨l,k⟩ := p (shifted hi z)
  exact ⟨l,(turn_iff h hi _ _).mpr k⟩

def action (h : Artin s (n+1)) : GroupOn n →* Equiv.Perm (Fin n × G) :=
  place (artin h) 0 n (by omega)

theorem action_generator (h : Artin s (n+1)) (k : Fin (n-1)) :
    action h (generator n k) = step s n k := by
  rw [action,placed,Nat.zero_add]

def turns (h : Artin s (n+1)) : Subgroup (GroupOn n) := (framings s n).comap (action h)

instance (h : Artin s (n+1)) : (turns h).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← show Subgroup.closure (Set.range (generator n)) = ⊤ by
    rw [generator,PresentedGroup.closure_range_of],Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro b
  rw [turns,Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_mul,map_inv,action_generator]
  exact Subgroup.mem_normalizer_iff.mp (normalizes h (by omega : i.val+1 < n)) _

end Double

end CatLib.Frobenius.Growth
