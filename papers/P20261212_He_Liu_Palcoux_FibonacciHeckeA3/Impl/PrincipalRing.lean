/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Based
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Linear recovery of the exceptional ring from a single column

Right multiplication by the depth-two object and duality already fix
the entire table. The difference of two solutions vanishes on five
independent vectors obtained by applying the same column repeatedly
to the unit. Only coordinates at 2 and 3 remain. Cyclic symmetry and
the two entries of the commutation relation at those labels finish
the calculation.
-/

@[expose] public section
namespace CatLib.MoritaClassification.HeckeCenter.Exceptional
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem basedLaws : based.Laws 0 dual := by decide +kernel

private def shift (j k : Fin 7) : ℤ := (based j 1 k : ℤ)

private def Intertwines (f : Fin 7 → Fin 7 → ℤ) : Prop :=
  ∀ j k, ∑ a, f j a * shift a k = ∑ a, shift j a * f a k

private theorem axis (f : Fin 7 → Fin 7 → ℤ) (h : Intertwines f)
    (z : ∀ k, f 0 k = 0) (u : ∀ k, f 1 k = 0) (k : Fin 7) :
    f 6 k = 0 ∧ f 5 k = - f 2 k ∧ f 4 k = f 2 k - f 3 k := by
  have van (v : Fin 7 → ℤ) (q : ∀ l, ∑ j, v j * f j l = 0) (l : Fin 7) :
      ∑ j, v j * ∑ a, shift j a * f a l = 0 := by
    simp_rw [← h _ _,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => by rw [← Finset.sum_mul,q,zero_mul]
  have a (l : Fin 7) : f 6 l = 0 := by
    have p := h 1 l
    norm_num [u,z,shift,based,Fin.sum_univ_succ] at p
    exact p.symm
  have b (l : Fin 7) : f 2 l + f 3 l + f 4 l + 2 * f 5 l = 0 := by
    have p := h 6 l
    norm_num [u,z,a,shift,based,Fin.sum_univ_succ] at p
    omega
  have c := van ![0,0,1,1,1,2,0] (by intro l; simpa [Fin.sum_univ_succ,add_assoc] using b l) k
  norm_num [shift,based,Fin.sum_univ_succ,u,z,a] at c
  have p := b k
  exact ⟨a k,by omega,by omega⟩

private theorem determine (f : Fin 7 → Fin 7 → Fin 7 → ℤ)
    (z : ∀ i k, f i 0 k = 0) (u : ∀ i k, f i 1 k = 0)
    (h : ∀ i, Intertwines (f i))
    (cyc : ∀ i j k, f i j (dual k) = f j k (dual i)) : ∀ i j k, f i j k = 0 := by
  let x (i j k : Fin 7) := f i j (dual k)
  have r (i j k) : x i j k = x j k i := cyc _ _ _
  have q (i k) := axis (f i) (h i) (z i) (u i) (dual k)
  have all (i k : Fin 7) (a : x i 2 k = 0) (b : x i 3 k = 0) : ∀ j, x i j k = 0 := by
    have p := q i k
    unfold x at *
    intro j
    fin_cases j
    · exact z _ _
    · exact u _ _
    · exact a
    · exact b
    · exact p.2.2.trans (by rw [a,b,sub_zero])
    · exact p.2.1.trans (by rw [a,neg_zero])
    · exact p.1
  have v6 (i j) : x i j 6 = 0 := (r i j 6).trans (q j i).1
  have v5 (i j) : x i j 5 = -x i j 2 := by
    rw [r i j 2,r i j 5]
    exact (q j i).2.1
  have v4 (i j) : x i j 4 = x i j 2 - x i j 3 := by
    rw [r i j 2,r i j 3,r i j 4]
    exact (q j i).2.2
  have a (i) : x i 3 2 = x i 2 2 - x i 2 3 := by
    have e := h i 2 2
    have p : f i 2 6 = 0 := v6 i 2
    have t := (axis (f i) (h i) (z i) (u i) 2).1
    norm_num [shift,based,Fin.sum_univ_succ,p,t] at e
    exact e.symm.trans (v4 i 2)
  have b (i) : x i 3 3 = -x i 2 2 := by
    have e := h i 2 4
    have p : f i 2 6 = 0 := v6 i 2
    have t := (axis (f i) (h i) (z i) (u i) 4).1
    norm_num [shift,based,Fin.sum_univ_succ,p,t] at e
    exact e.symm.trans (v5 i 2)
  have zeros : x 2 2 2 = 0 ∧ x 2 2 3 = 0 := by
    have a₂ := a 2
    have a₃ := a 3
    have b₂ := b 2
    have t := r 2 2 3
    have q' := r 2 3 2
    have p := r 3 2 3
    have s := r 2 3 3
    omega
  have inner (i : Fin 7) (p : i = 2 ∨ i = 3) : ∀ j k, x i j k = 0 := by
    have t : x i 2 2 = 0 ∧ x i 2 3 = 0 := by
      rcases p with rfl | rfl
      · exact zeros
      · exact ⟨(r 3 2 2).trans zeros.2,(r 3 2 3).trans ((b 2).trans (by rw [zeros.1,neg_zero]))⟩
    have e := all i 2 t.1 ((a i).trans (by rw [t.1,t.2,sub_zero]))
    have f' := all i 3 t.2 ((b i).trans (by rw [t.1,neg_zero]))
    exact fun j k => (r i j k).trans
      (all j i ((r i j 2).symm.trans (e j)) ((r i j 3).symm.trans (f' j)) k)
  intro i j k
  rw [← basedLaws.dual_involutive k]
  exact all i (dual k) ((r _ _ _).trans (inner 2 (.inl rfl) _ _))
    ((r _ _ _).trans (inner 3 (.inr rfl) _ _)) j

private theorem commute {t : FusionTable 7} (h : t.Laws 0 dual)
    (col : ∀ i k, t i 1 k = based i 1 k) (i : Fin 7) :
    Intertwines (fun j k => (t i j k : ℤ)) := by
  intro j k
  simp only [shift,← col,← Nat.cast_mul,← Nat.cast_sum]
  exact congrArg Nat.cast (h.assoc i j 1 k)

/-- The marked depth-two column determines every multiplication coefficient. -/
theorem of_column {t : FusionTable 7} (h : t.Laws 0 dual)
    (col : ∀ i k, t i 1 k = based i 1 k) : t = based := by
  let f := fun i j k => (t i j k : ℤ) - based i j k
  have z (i k) : f i 0 k = 0 := by simp [f,h.rightUnit,basedLaws.rightUnit]
  have u (i k) : f i 1 k = 0 := by simp [f,col]
  have cyc (i j k) : f i j (dual k) = f j k (dual i) := by
    unfold f
    rw [h.coeff_cyclic,basedLaws.coeff_cyclic]
  have comm (i) : Intertwines (f i) := by
    intro j k
    simp only [f,sub_mul,mul_sub,Finset.sum_sub_distrib]
    rw [commute h col i j k,commute basedLaws (fun _ _ => rfl) i j k]
  funext i j k
  exact Int.ofNat_injective (sub_eq_zero.mp (determine f z u comm cyc i j k))

end CatLib.MoritaClassification.HeckeCenter.Exceptional
