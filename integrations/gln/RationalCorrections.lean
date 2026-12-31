/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:09:22 +08:00
-/
import integrations.gln.SectionRelations
import integrations.gln.BoundedSections
import CatLib.FusionCategory.Frobenius.HomogeneousFractions

/-! # Correcting local homogeneous fractions by relations -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}
variable {F : Type} [Field F] [Algebra k F] {v : Fin (n+1) → F}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    {d m : ℕ} {i j : Fin (n+1)} {b c : F} {x : K}
open MvPolynomial Pieces

def den (i : Fin (n+1)) (m : ℕ) : Fin (n+1) → ℕ := fun j => if i = j then m else 0

theorem mon_den : mon v (den i m) = v i ^ m := by
  unfold mon
  rw [Finset.prod_eq_single i]
  · simp [den]
  · intro j _ e; simp [den,e.symm]
  simp

theorem witness_diff (hi : i ∈ I) (hj : j ∈ I)
    (h : Witness k v w i d b x) (g : Witness k v w j d c x) :
    b - c ∈ LinearMap.range (((relations k hv hw).move d).value I) := by
  obtain ⟨a,P,hP,eP,tP⟩ := h
  obtain ⟨q,Q,hQ,eQ,tQ⟩ := g
  let H := P * X j ^ q - Q * X i ^ a
  have hH : H.IsHomogeneous (a+q+d) := by
    exact (show (P * X j ^ q).IsHomogeneous (a+q+d) by
      rw [Nat.add_right_comm]; exact hP.mul (isHomogeneous_X_pow _ _)).sub (by
        rw [Nat.add_comm a q,Nat.add_right_comm]; exact hQ.mul (isHomogeneous_X_pow _ _))
  have eq : aeval w H = 0 := by
    simp only [H,map_mul,map_sub,map_pow,aeval_X,tP,tQ]; ring
  have rel := (rel_grade v hv hw k).mpr ⟨H,hH,eq,rfl⟩
  let y : ((relations k hv hw).move d).graded.Frac I :=
    ⟨den i a + den j q,fun t ht => by
      simp [den,show i ≠ t by rintro rfl; contradiction,show j ≠ t by rintro rfl; contradiction],
    aeval v H, by
      change _ ∈ (relations k hv hw).part ((∑ t, ((den i a + den j q) t : ℤ)) + d)
      simp [den,Finset.sum_add_distrib] at rel ⊢
      exact rel⟩
  refine ⟨GradedModule.sec.mk _ _ y,?_⟩
  change aeval v H / mon v (den i a + den j q) = b - c
  rw [mon_sum,mon_den,mon_den,div_eq_iff (mul_ne_zero (pow_ne_zero a (hv i)) (pow_ne_zero q (hv j)))]
  simp only [H,map_mul,map_sub,map_pow,aeval_X,eP,eQ]; ring

theorem zero_witness (h : b ∈ LinearMap.range
    (((relations k hv hw).move d).value (Idx.img n (point i)))) :
    Witness k v w i d b 0 := by
  obtain ⟨z,rfl⟩ := h
  induction z using Quotient.ind with
  | _ a =>
    obtain ⟨e,t⟩ := one_denom ((relations k hv hw).move d) a
    have h := a.hnum
    change a.num ∈ (relations k hv hw).part ((∑ j, (a.denExp j : ℤ)) + d) at h
    rw [t,← Nat.cast_add] at h
    obtain ⟨P,hP,tP,eP⟩ := (rel_grade v hv hw k).mp h
    refine ⟨a.denExp i,P,hP,?_,by rw [zero_mul]; exact tP⟩
    change aeval v P = a.num / mon v a.denExp * v i ^ a.denExp i
    rw [e,div_mul_cancel₀ _ (pow_ne_zero _ (hv i)),eP]

end CatLib.Frobenius.Gln.Sections
