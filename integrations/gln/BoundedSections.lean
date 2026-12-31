/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:05:22 +08:00
-/
import integrations.gln.ChartFractions
import integrations.gln.GradedGenerators
import integrations.gln.CechCorrections
import CatLib.FusionCategory.Frobenius.ProjectiveBounds

/-! # Identifying the Čech localizations of the module of bounded sections -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I : Finset (Fin (n+1))} {J : Type} [Fintype J]
    {U : Fin (n+1) → Subring K} {T : Fin (n+1) → Fin (n+1) → Subring K}
    {a : J → K} {m d : ℕ} {x : K}

open Pieces

theorem one_denom (L : Pieces k w) {i : Fin (n+1)}
    (b : L.graded.Frac (Idx.img n (point i))) :
    mon w b.denExp = w i ^ b.denExp i ∧
    ∑ j, (b.denExp j : ℤ) = b.denExp i := by
  have h (j) (e : j ≠ i) : b.denExp j = 0 := b.hden j (by simp [Idx.img,point,e])
  unfold mon
  constructor
  · rw [Finset.prod_eq_single i]
    · intro j _ e; rw [h j e,pow_zero]
    simp
  rw [Finset.sum_eq_single i]
  · intro j _ e; rw [h j e,Nat.cast_zero]
  simp

theorem bounded_of_piece (C : Cover k w U T)
    (g : ∀ j, Bounded w U m (a j))
    (h : x ∈ (generate k w a C.nz).part d) :
    Bounded w U (d+m) x := by
  obtain ⟨P,hP,rfl⟩ := (piece C.nz).mp h
  intro i
  rw [Finset.sum_div]
  apply Subring.sum_mem
  intro j _
  have f : MvPolynomial.aeval w (P j) ∈ forms k w d := by
    rw [← eval_forms]
    exact ⟨_,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hP j),rfl⟩
  rw [mul_comm,Nat.add_comm d m]
  exact C.multiply (g j) f i

theorem upper (C : Cover k w U T) (g : ∀ j, Bounded w U m (a j))
    (i : Fin (n+1)) (y : ((generate k w a C.nz).move d).graded.sec (Idx.img n (point i))) :
    ((generate k w a C.nz).move d).value _ y / w i ^ (d+m) ∈ U i := by
  induction y using Quotient.ind with
  | _ b =>
    obtain ⟨e,t⟩ := one_denom ((generate k w a C.nz).move d) b
    have h := b.hnum
    change b.num ∈ (generate k w a C.nz).part ((∑ j, (b.denExp j : ℤ)) + d) at h
    rw [t,← Nat.cast_add] at h
    change b.num / mon w b.denExp / w i ^ (d+m) ∈ U i
    rw [e,div_div,← pow_add,← add_assoc]
    exact bounded_of_piece C g h i

theorem local_span {i : Fin (n+1)} (C : Cover k w U T) (hi : i ∈ I)
    (h : x ∈ Submodule.span (affine k w i) (range a)) :
    w i ^ d * x ∈ LinearMap.range (((generate k w a C.nz).move d).value I) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact Pieces.in_range _ (start _ j) i d I
  | zero => simp
  | add _ _ _ _ u v => rw [mul_add]; exact add_mem u v
  | smul c _ _ u =>
    rw [mul_smul_comm]
    exact chart_mul _ hi c.2 u

theorem lower (C : Cover k w U T) (g : ∀ i, ∀ y ∈ U i,
    w i ^ m * y ∈ Submodule.span (affine k w i) (range a))
    {i j : Fin (n+1)} (hi : i ∈ I) (hj : j ∈ I)
    (h : x / w i ^ (d+m) ∈ T i j) :
    x ∈ LinearMap.range (((generate k w a C.nz).move d).value I) := by
  obtain ⟨b,hb⟩ := C.clear i j _ h
  have u := local_span (d := d) C hi (g i _ hb)
  have v := chart_mul _ hj ((affine k w j).pow_mem (ratio k w j i) b) u
  convert v using 1
  have ni := C.nz i
  have nj := C.nz j
  rw [pow_add,div_pow,div_pow]
  field_simp

end CatLib.Frobenius.Gln.Sections
