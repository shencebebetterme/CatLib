/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ValuedClusters
public import CatLib.FusionCategory.Frobenius.MarkedInertia.LabelCover

/-! # Polynomial curves for the prescribed disk twists
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {k E : Type} [Field k] [Field E] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {x y : E} {a b : k}

variable {n : ℕ} {z : Fin n → E} {Z : Set (Form n)} {c : Form n → k}
    {A : Set (Fin n)} {v : Fin n → k} {s : k} {t y₀ : E}

open CatLib.PlaneConfiguration

open Polynomial ColoredCoordinates ColoredCoordinates.RootFrame
variable {p : ℕ} [CharP k p] {s₀ : Equiv.Perm (Fin n)} {e : Edge n}
    {ι : Type*} {w : Fin n → ι}

variable (k) in
def uncentered (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) (i : Fin n) : k[X] :=
  C (numbered k s i) * (if i ∈ A then X else 1)

variable (k) in
def diskOffset (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) : k[X] :=
  C (n:k)⁻¹ * (1 - ∑ j, uncentered k s A j)

variable (k) in
def diskLine (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) (i : Fin n) : k[X] :=
  uncentered k s A i + diskOffset k s A

omit [CharP k p] in
theorem disk_sum (hn : (n:k) ≠ 0) (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) :
    ∑ i, diskLine k s A i = 1 := by
  simp only [diskLine,diskOffset,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← map_natCast C,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul,
    add_sub_cancel]

theorem disk_regular (w : Fin n → ι) (large : n < p)
    (s : Equiv.Perm (Fin n)) (A : Set (Fin n)) :
    MvPolynomial.aeval (diskLine k s A) (orderedDivisor w k) ≠ 0 := by
  let z := fun i => eval 1 (diskLine k s A i)
  have t (i) : z i = numbered k s i + eval 1 (diskOffset k s A) := by
    by_cases h : i ∈ A <;> simp [z,diskLine,uncentered,h]
  have f : Injective z := fun _ _ eq =>
    (numbered_cluster (k := k) large s univ).inside (mem_univ _) (mem_univ _)
      (add_right_cancel (by rwa [← t,← t]))
  intro e
  apply (distinct_ordered (k := k) w z).mpr f
  have r := congrArg (aeval (R := k) (1:k)) e
  rw [map_zero,← AlgHom.comp_apply] at r
  have eq : (aeval (R := k) (1:k)).comp (MvPolynomial.aeval (diskLine k s A)) =
      MvPolynomial.aeval (R := k) z := by
    ext
    simp [z]
  rwa [eq] at r

omit [CharP k p] in
theorem disk_difference (m : diff e ∈ vanishing A) :
    form (diskLine k s₀ A) (diff e) =
      C (numbered k s₀ e.val.1 - numbered k s₀ e.val.2) * X := by
  obtain ⟨u,v⟩ := (vanishing_iff _).mp m
  simp only [diff,form,diskLine,uncentered,u,v,ite_true,add_sub_add_right_eq_sub,map_sub,sub_mul]


theorem disk_scaled {l : Type} [Field l] (large : n < p) (hn : (n:l) ≠ 0)
    (u : l[X] →+* E) (small : Reads j (u X) 0) (nz : u X ≠ 0) :
    Scaled j (u ∘ diskLine l s₀ A) (vanishing A) (terms A (numbered k s₀) 1) := by
  apply Scaled.cluster (y₀ := u (diskOffset l s₀ A)) (numbered_cluster large _ _) nz small
  · intro i h
    simp only [comp_apply,diskLine,uncentered,h,ite_true,map_add,add_sub_cancel_right,
      map_mul,mul_div_cancel_right₀ _ nz]
    simpa [numbered] using (reads_numbered (j := j) s₀ i)
  · intro i h
    simp only [comp_apply,diskLine,uncentered,h,ite_false,map_add,add_sub_cancel_right,
      mul_one]
    simpa [numbered] using (reads_numbered (j := j) s₀ i)
  rw [show ∑ i, (u ∘ diskLine l s₀ A) i = 1 from by
    simp only [comp_apply,← map_sum,disk_sum hn,map_one]]
  exact Reads.one j

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
