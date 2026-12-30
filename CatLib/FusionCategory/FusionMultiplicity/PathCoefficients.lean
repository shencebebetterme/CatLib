/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:29:28 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorCoordinates

/-! # Reading coefficients of sums over occupied paths -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels
set_option backward.isDefEq.respectTransparency false
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
namespace PathCoefficients

private theorem read_sum {V : Type*} [AddCommGroup V] [Module k V]
    (P Q : I → M → Bool) (r : Path I M → V →ₗ[k] k) (v : Path I M → V)
    (h : ∀ p q, r p (v q) = if q = p ∧ (P q.1 q.2.1 && Q q.1 q.2.2) then 1 else 0)
    (w : ∀ g, {i // P g i} → {j // Q g j} → k)
    (g : I) (n : {i // P g i}) (o : {j // Q g j}) :
    r (g,n,o) (∑ t, ∑ i, ∑ j, w t i j • v (t,i,j)) = w g n o := by
  simp only [map_sum,map_smul,h]
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single o]
      · simp [n.property,o.property]
      · intro j _ hj
        simp [show j.val ≠ o.val from fun e => hj (Subtype.ext e)]
      · simp
    · intro i _ hi
      simp [show i.val ≠ n.val from fun e => hi (Subtype.ext e)]
    · simp
  · intro t _ ht
    simp [ht]
  · simp

variable (N) (a b c d : I)
local notation "L" => GradedVec.line k

/-- Recover a coefficient in a right-associated tree. -/
theorem right (w : ∀ g, N.Slot b c g → N.Slot a g d → k) (g : I)
    (n : N.Slot b c g) (o : N.Slot a g d) :
    N.readRight a b c d (g,n,o)
      (∑ t, ∑ i, ∑ j, w t i j • N.pure (L a) _ a t d j (lineOne a)
        (N.pure (L b) (L c) b c t i (lineOne b) (lineOne c))) = w g n o :=
  read_sum (N.allows b c) (fun f => N.allows a f d) (N.readRight a b c d)
    (N.rightPath a b c d) (N.readRight_path a b c d) w g n o

/-- Recover a coefficient in a left-associated tree. -/
theorem left (w : ∀ g, N.Slot a b g → N.Slot g c d → k) (g : I)
    (n : N.Slot a b g) (o : N.Slot g c d) :
    N.readLeft a b c d (g,n,o)
      (∑ t, ∑ i, ∑ j, w t i j • N.pure _ (L c) t c d j
        (N.pure (L a) (L b) a b t i (lineOne a) (lineOne b)) (lineOne c)) = w g n o :=
  read_sum (N.allows a b) (fun f => N.allows f c d) (N.readLeft a b c d)
    (N.leftPath a b c d) (N.readLeft_path a b c d) w g n o

end PathCoefficients
end CatLib.FusionMultiplicity.Rules
