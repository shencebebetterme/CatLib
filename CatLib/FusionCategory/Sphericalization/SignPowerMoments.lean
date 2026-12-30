/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:58:00 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.TensorCategory.TensorPower.Grothendieck
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Ordinary and signed power moments of the spherical cover

Two orthogonal tables of ordinary and signed characters recover the
multiplicity of the negative unit in a tensor power. The difference of
their power moments is twice the multiplicity, since the ordinary sector
adds the two lifts while the signed sector subtracts them.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- A normalized column in the dual table recovers one coordinate.
The two tables may differ, for example by conjugation. -/
theorem weighted_biorthogonal_row_sum {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (A B : Matrix ι ι F) (u : ι) (one : ∀ i, B i u = 1)
    (orth : ∀ i k, i ≠ k → ∑ j, A i j * B k j = 0)
    (D : ι → F) (norm : ∀ i, D i = ∑ j, A i j * B i j) (nz : ∀ i, D i ≠ 0)
    (v : ι → F) : ∑ i, (∑ j, A i j * v j) / D i = v u := by
  let V := Matrix.of (fun i j => B j i * (D j)⁻¹)
  have eq : A * V = 1 := by
    ext i k
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [V,Matrix.of_apply,← mul_assoc,← Finset.sum_mul]
    split
    · subst k
      simp only [← norm,mul_inv_cancel₀ (nz i)]
    · rename_i h
      rw [orth i k h,zero_mul]
  have inv : V * A = 1 := mul_eq_one_comm.mp eq
  have recov : (V.mulVec (A.mulVec v)) u = v u := by
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  refine Eq.trans ?_ recov
  exact Finset.sum_congr rfl fun i _ => by
    change (∑ j, A i j * v j) / D i = B i u * (D i)⁻¹ * (∑ j, A i j*v j)
    rw [one,one_mul,div_eq_mul_inv,mul_comm]

/-- The normalized column of a bilinearly orthogonal table recovers the
corresponding coordinate by weighting with inverse row norms. -/
theorem weighted_orthogonal_row_sum {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Matrix ι ι F) (u : ι) (one : ∀ i, A i u = 1)
    (orth : ∀ i k, i ≠ k → ∑ j, A i j*A k j = 0)
    (D : ι → F) (norm : ∀ i, D i = ∑ j, A i j ^ 2) (nz : ∀ i, D i ≠ 0)
    (v : ι → F) : ∑ i, (∑ j, A i j * v j) / D i = v u :=
  weighted_biorthogonal_row_sum A A u one orth D (fun i => by simpa only [sq] using norm i) nz v

namespace IntrinsicSphericalization
open CategoryTheory MonoidalCategory BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : ℕ} [NeZero r] (e : Fin r ≃ SimpleClass C) (e0 : e 0 = fusionUnitClass ℂ)

private def liftCount (X : Cover C) (s : Bool) (i : Fin r) : ℂ :=
  Module.finrank ℂ (((simpleClasses C) (s,e i)).rep ⟶ X)

omit [NeZero r] in
private theorem lift_character_expansion (X : Cover C) (χ : GrothendieckRing (Cover C) →+* ℂ)
    (d : Fin r → ℂ) (s : Bool → ℂ)
    (vals : ∀ b j, χ (GrothendieckRing.of (signedObject C b (e j))) = s b * d j) :
    χ (GrothendieckRing.of X) =
      ∑ j, d j * (s false * liftCount e X false j + s true * liftCount e X true j) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let E := (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses C)
  rw [GrothendieckRing.of_eq_sum_simples ℂ X,map_sum,← E.sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have iso (b) : (E (b,j)).rep ≅ signedObject C b (e j) := signedObjectIso C b (e j)
  simp only [map_mul,map_natCast,zsmul_eq_mul,Int.cast_natCast,GrothendieckRing.of_iso (iso _),vals]
  change liftCount e X true j * (s true * d j) + liftCount e X false j * (s false * d j) = _
  ring

include e0 in
private theorem sector_moment (A : Matrix (Fin r) (Fin r) ℂ) (one : ∀ i, A i 0 = 1)
    (orth : ∀ i k, i ≠ k → ∑ j, A i j*A k j = 0)
    (D : Fin r → ℂ) (norm : ∀ i, D i = ∑ j, A i j ^ 2) (nz : ∀ i, D i ≠ 0)
    (s : Bool → ℂ) (pos : s false = 1)
    (row : ∀ i, ∃ χ : GrothendieckRing (Cover C) →+* ℂ, ∀ b j,
      χ (GrothendieckRing.of (signedObject C b (e j))) = s b * A i j)
    (j : Fin r) (n : ℕ) :
    let X := tensorPowerObject (positive C (e j)) n
    ∑ i, A i j ^ n / D i = liftCount e X false 0 +
      s true * (Module.finrank ℂ (signObject C ⟶ X) : ℂ) := by
  intro X
  let v := fun k => s false * liftCount e X false k + s true * liftCount e X true k
  have entry (i) : A i j ^ n = ∑ k, A i k * v k := by
    obtain ⟨χ,vals⟩ := row i
    have val : χ (GrothendieckRing.of (positive C (e j))) = A i j :=
      (vals false j).trans (by rw [pos,one_mul])
    have h := lift_character_expansion e X χ (A i) s vals
    exact Eq.trans (by dsimp only [X]; rw [GrothendieckRing.of_tensorPowerObject,map_pow,val]) h
  have sign : ((simpleClasses C) (true,e 0)).rep ≅ signObject C := by
    rw [e0]
    exact signedObjectIso C true _ ≪≫ oppositeIso C (positiveLiftUnitIso C)
  have neg : liftCount e X true 0 = (Module.finrank ℂ (signObject C ⟶ X) : ℂ) :=
    congrArg Nat.cast ((Linear.homCongr ℂ sign (Iso.refl X)).finrank_eq)
  simp_rw [entry]
  rw [weighted_orthogonal_row_sum A 0 one orth D norm nz v]
  dsimp only [v]
  rw [pos,one_mul,neg]


include e0 in
/-- The ordinary and signed power sums over arbitrary rank differ by
twice the multiplicity of the negative lift of the tensor unit. -/
theorem ordinary_sub_signed_power_moment (A B : Matrix (Fin r) (Fin r) ℂ)
    (a1 : ∀ i, A i 0 = 1) (b1 : ∀ i, B i 0 = 1)
    (ao : ∀ i k, i ≠ k → ∑ j, A i j*A k j = 0)
    (bo : ∀ i k, i ≠ k → ∑ j, B i j*B k j = 0)
    (am : ∀ i j k, A i j * A i k = ∑ l, (categoryTable ℂ e j k l : ℂ)*A i l)
    (bm : ∀ i j k, B i j * B i k = ∑ l, (signedCoefficient C (e j) (e k) (e l) : ℂ)*B i l)
    (D E : Fin r → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (h : ∀ i, E i = ∑ j, B i j ^ 2)
    (dn : ∀ i, D i ≠ 0) (en : ∀ i, E i ≠ 0) (j : Fin r) (n : ℕ) :
    ∑ i, (A i j ^ n / D i - B i j ^ n / E i) =
      2 * (Module.finrank ℂ (signObject C ⟶ tensorPowerObject (positive C (e j)) n) : ℂ) := by
  have ordinary (i) : ∃ χ : GrothendieckRing (Cover C) →+* ℂ, ∀ b k,
      χ (GrothendieckRing.of (signedObject C b (e k))) = 1 * A i k := by
    obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table e (A i)
      (by rw [← e0,Equiv.symm_apply_apply,a1];exact one_ne_zero) (am i)
    refine ⟨χ.comp (forgetGrothendieckRing C),fun b k => ?_⟩
    rw [RingHom.comp_apply,forgetGrothendieckRing_of,one_mul]
    cases b <;> exact hχ k
  have signed (i) : ∃ χ : GrothendieckRing (Cover C) →+* ℂ, ∀ b k,
      χ (GrothendieckRing.of (signedObject C b (e k))) = SphericalCover.signScalar b * B i k := by
    let f (l) := B i (e.symm l)
    have unit : f (fusionUnitClass ℂ) = 1 := by dsimp only [f];rw [← e0,Equiv.symm_apply_apply,b1]
    have product (a b) : f a * f b = ∑ l, (signedCoefficient C a b l : ℂ) * f l := by
      obtain ⟨k,rfl⟩ := e.surjective a
      obtain ⟨l,rfl⟩ := e.surjective b
      rw [← e.sum_comp]
      simp only [f,Equiv.symm_apply_apply,bm i k l]
    obtain ⟨χ,hχ⟩ := character_of_signed_table C f unit product
    exact ⟨χ,fun b k => by rw [hχ];simp only [f,Equiv.symm_apply_apply]⟩
  rw [Finset.sum_sub_distrib,
    sector_moment e e0 A a1 ao D d dn (fun _ => 1) rfl ordinary j n,
    sector_moment e e0 B b1 bo E h en SphericalCover.signScalar rfl signed j n]
  simp only [SphericalCover.signScalar,BoolSign.odd]
  ring

end IntrinsicSphericalization
end CatLib
