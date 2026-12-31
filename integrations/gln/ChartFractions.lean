/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:02:38 +08:00
-/
import integrations.gln.FractionSections

/-! # The image of each Čech localization is a module over the chart ring -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}

namespace Pieces

variable (L : Pieces k w)
variable {x y : K} {i j : Fin (n+1)}

theorem coord_pow {d : ℤ} (hx : x ∈ L.part d) (i : Fin (n+1)) (m : ℕ) :
    w i ^ m * x ∈ L.part (d+m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc,pow_succ',mul_assoc]
    exact L.advance i _ _ ih

theorem in_range (hx : x ∈ L.part 0) (i : Fin (n+1)) (m : ℕ) (I : Finset (Fin (n+1))) :
    w i ^ m * x ∈ LinearMap.range ((L.move m).value I) := by
  have h := L.coord_pow hx i m
  let y : (L.move m).graded.Frac I :=
    ⟨0,fun _ _ => rfl,w i ^ m * x,by
      change _ ∈ L.part (_ + (m:ℤ))
      simpa using h⟩
  refine ⟨GradedModule.sec.mk _ _ y,?_⟩
  rw [value_mk]
  change w i ^ m * x / mon w 0 = _
  simp [mon]

theorem ratio_mul (hi : i ∈ I) (j : Fin (n+1)) (hx : x ∈ LinearMap.range (L.value I)) :
    (w j / w i) * x ∈ LinearMap.range (L.value I) := by
  obtain ⟨y,rfl⟩ := hx
  induction y using Quotient.ind with
  | _ a =>
    let e : Fin (n+1) → ℕ := Pi.single i (1:ℕ)
    have he : ∀ t ∉ I, e t = 0 := fun t ht => Pi.single_eq_of_ne (show t ≠ i from
      fun eq => ht (eq.symm ▸ hi)) _
    let b : L.graded.Frac I :=
      ⟨a.denExp + e,GradedModule.Frac.supp_add I a.hden he,w j * a.num,by
        simp only [Pi.add_apply,Nat.cast_add,Finset.sum_add_distrib]
        have E : ∑ t, (e t : ℤ) = 1 := by simp [e,Pi.single_apply]
        rw [E]
        exact L.advance j _ _ a.hnum⟩
    refine ⟨GradedModule.sec.mk _ _ b,?_⟩
    have em : mon w e = w i := by
      unfold mon
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ h
        simp [e,Pi.single_eq_of_ne h]
      simp
    change w j * a.num / mon w (a.denExp+e) = (w j/w i) * (a.num/mon w a.denExp)
    rw [mon_sum,em,mul_comm _ (w i),div_mul_div_comm]

theorem chart_mul (hi : i ∈ I) (hy : y ∈ Algebra.adjoin k (range fun t => w t / w i))
    (hx : x ∈ LinearMap.range (L.value I)) : y*x ∈ LinearMap.range (L.value I) := by
  induction hy using Algebra.adjoin_induction generalizing x with
  | mem _ h => obtain ⟨j,rfl⟩ := h; exact L.ratio_mul hi j hx
  | algebraMap c =>
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hx
  | add _ _ _ _ h g =>
    rw [add_mul]
    exact add_mem (h hx) (g hx)
  | mul _ _ _ _ h g =>
    rw [mul_assoc]
    exact h (g hx)

end Pieces

end CatLib.Frobenius.Gln.Sections
