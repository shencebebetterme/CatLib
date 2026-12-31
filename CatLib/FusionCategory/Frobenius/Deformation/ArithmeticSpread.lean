/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:35:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.NonconstantCurves

/-! # Spreading a tuple to a complete arithmetic ring

Every relation holds identically, the chosen open condition holds
at the closed point and no positive-dimensional branch loses all
of the original parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000


open IsLocalRing

variable {I : Type} {R : Type} [CommRing R]

def Specializes (x : I → ℂ) (y : I → R) : Prop :=
  ∀ p : Poly I, atPoint x p = 0 → atPoint y p = 0

theorem Specializes.map {x : I → ℂ} {y : I → R} (h : Specializes x y)
    {B : Type} [CommRing B] (f : R →+* B) : Specializes x (f ∘ y) := by
  intro p hp
  rw [← map_at,h p hp,map_zero]

theorem spread [Finite I] {x : I → ℂ} {J : Set I} (u : AlgebraicIndepOn ℤ x J)
    {g : Poly I} (h : atPoint x g ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (_ : Finite (ResidueField R))
      (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : CharP (ResidueField R) ℓ)
      (p : Ideal R) (_ : p.IsPrime) (y : I → R), 2 < ℓ ∧ (ℓ : R) ∉ p ∧
      Nat.card J < (maximalIdeal (R ⧸ p)).height ∧ Specializes x y ∧
      IsUnit (atPoint y g) ∧ Varying y := by
  let a := 2 * g
  have z : atPoint x a ≠ 0 := by
    rw [show a = 2 * g from rfl,map_mul,map_ofNat]
    exact mul_ne_zero (by norm_num) h
  let s := insert (atPoint x a)⁻¹ (range x)
  have hs : s.Finite := (finite_range x).insert _
  have : Algebra.FiniteType ℤ (base x a) := .adjoin_of_finite hs
  obtain ⟨m,hm,t⟩ := closed_model (x := x ∘ (Subtype.val : J → I)) u hs
    (fun i => mem_insert_of_mem _ (mem_range_self i.val))
  obtain ⟨B,_,_,_,_,_,f,p,hp,e,n,d⟩ := complete_model hm t
  let F := ResidueField B
  let ℓ := ringChar F
  have l : ℓ.Prime := CharP.prime_ringChar F
  let y := f ∘ entries x a
  have w : IsUnit (atPoint y a) := by
    rw [← map_at]
    exact (isUnit_of_mul_isUnit_right (show IsUnit (inverse x a * atPoint (entries x a) a) by
      rw [inverse_mul z]; exact isUnit_one)).map _
  rw [show a = 2 * g from rfl,map_mul,map_ofNat,IsUnit.mul_iff] at w
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ℓ,⟨l⟩,ringChar.charP F,p,hp,y,?_,n _ l.ne_zero,d,?_,w.2,varying z f m e⟩
  · refine lt_of_le_of_ne l.two_le (fun v => ?_)
    have k := (w.1.map (residue B)).ne_zero
    rw [map_ofNat] at k
    exact k (by simpa only [← v,Nat.cast_ofNat] using CharP.cast_eq_zero F ℓ)
  · intro q hq
    rw [← map_at]
    have t : atPoint (entries x a) q = 0 := Subtype.ext ((eval_entries x a q).trans hq)
    exact (congrArg f t).trans (map_zero f)

end CatLib.Frobenius.Deformation
