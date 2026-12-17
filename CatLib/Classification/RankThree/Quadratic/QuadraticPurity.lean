/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.SphericalCover.SignedDescent

/-! # Recovering the spherical sign choices from the Casimir trace -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open CategoryTheory CatLib CatLib.RankTwo SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false

private theorem align {a b : ℤ} {A B : ℕ} (ha : |a| = A)
    (h : a*b = (A : ℤ)*B) (pos : 0 < A) :
    ∃ s : Bool, signInt s * a = A ∧ signInt s * b = B := by
  rcases le_or_gt 0 a with hp | hn
  · rw [abs_of_nonneg hp] at ha
    rw [ha] at h
    exact ⟨false,by simpa [signInt] using ha,by
      simpa [signInt] using mul_left_cancel₀ (by exact_mod_cast pos.ne' : (A : ℤ) ≠ 0) h⟩
  · rw [abs_of_neg hn] at ha
    have e : a = -(A : ℤ) := by omega
    rw [e,neg_mul,←mul_neg] at h
    exact ⟨true,by simpa [signInt] using ha,by
      simpa [signInt] using mul_left_cancel₀ (by exact_mod_cast pos.ne' : (A : ℤ) ≠ 0) h⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

include hu in
/-- Equality of the signed and unsigned Casimir traces descends a pivot when
both mixed coefficients are nonzero. The signed associativity equation forces
the relative signs as soon as all four absolute values are maximal. -/
theorem spherical_of_signed_trace_eq (P : Parameters)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) (hk : 0 < P.k) (hl : 0 < P.l) :
    let c := fun i j l => signedCoefficient sd (e i) (e j) (e l)
    7+3*c 1 1 2 ^ 2+3*c 2 2 1 ^ 2+c 1 1 1 ^ 2+c 2 2 2 ^ 2 = P.b → AdmitsSphericalStructure C := by
  intro c same
  let k := c 1 1 2
  let l := c 2 2 1
  let m := c 1 1 1
  let n := c 2 2 2
  have bound (i j r : Fin 3) : |c i j r| ≤ (selfDualTable P.k P.l P.m P.n i j r : ℤ) := by
    rw [←ht]
    exact (signedCoefficient_bounds sd _ _ _).1
  have bk : |k| ≤ (P.k : ℤ) := bound 1 1 2
  have bl : |l| ≤ (P.l : ℤ) := bound 2 2 1
  have bm : |m| ≤ (P.m : ℤ) := bound 1 1 1
  have bn : |n| ≤ (P.n : ℤ) := bound 2 2 2
  have sq {a : ℤ} {z : ℕ} (h : |a| ≤ (z : ℤ)) : a^2 ≤ (z:ℤ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg a) h 2
  have max {a : ℤ} {z : ℕ} (h : a^2 = (z:ℤ)^2) : |a| = (z:ℤ) := by
    rw [sq_eq_sq_iff_abs_eq_abs] at h
    simpa using h
  change 7+3*k^2+3*l^2+m^2+n^2 = 7+3*(P.k:ℤ)^2+3*(P.l:ℤ)^2+(P.m:ℤ)^2+(P.n:ℤ)^2 at same
  obtain ⟨ek,el,em,en⟩ : k^2 = (P.k:ℤ)^2 ∧ l^2 = (P.l:ℤ)^2 ∧ m^2 = (P.m:ℤ)^2 ∧ n^2 = (P.n:ℤ)^2 := by
    have := sq bk; have := sq bl; have := sq bm; have := sq bn
    omega
  have a := (canonicalSignedCharacter sd e hu).associativity
    (show liftDimension sd e 2 ≠ 0 from FusionCenter.simple_quantumDimension_ne_zero ℂ (lift sd (e 2).rep).1)
  change k^2+l^2=k*n+l*m+1 at a
  have orig : (P.k:ℤ)^2+(P.l:ℤ)^2=(P.k:ℤ)*P.n+(P.l:ℤ)*P.m+1 := by exact_mod_cast P.assoc
  have Ekn : k*n ≤ (P.k:ℤ)*P.n := (le_abs_self _).trans_eq (by rw [abs_mul,max ek,max en])
  have Elm : l*m ≤ (P.l:ℤ)*P.m := (le_abs_self _).trans_eq (by rw [abs_mul,max el,max em])
  obtain ⟨by_,K,N⟩ := align (b := n) (B := P.n) (max ek) (by omega) hk
  obtain ⟨bx,L,M⟩ := align (b := m) (B := P.m) (max el) (by omega) hl
  exact spherical_of_resigned_rankThree sd e hu ht bx by_ K L M N

end CatLib.RankThree
