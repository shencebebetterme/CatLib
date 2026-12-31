/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:03:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedNormalization

/-! # Clearing denominators without losing the residue generic point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

def primitiveSet {A : Type} [CommRing A] (W : ValuationSubring N) (e : A →+* N) : Submonoid A where
  carrier := {x | W.valuation (e x) = 1}
  one_mem' := by simp
  mul_mem' {x y} m n := by
    change W.valuation (e x) = 1 at m
    change W.valuation (e y) = 1 at n
    simp [m,n]

theorem integral_multiple {A : Type} [CommRing A] (f : A →+* N) (U D : Subring N)
    (inj : Injective f) (left : ∀ a, f a ∈ U) (right : ∀ a, f a ∈ D)
    (iv : ∀ a, W.valuation (f a) = 1 → (f a)⁻¹ ∈ U)
    (frac : ∀ x ∈ U, ∃ a b, W.valuation (f b) = 1 ∧ x * f b = f a)
    (m : x ∈ integralRing U) : ∃ a, W.valuation (f a) = 1 ∧ f a * x ∈ integralRing D := by
  let g := f.codRestrict U left
  let _ := g.toAlgebra
  let _ := f.toAlgebra
  have : IsScalarTower A U N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := primitiveSet W f
  have loc : IsLocalization M U := {
    map_units := fun a => by
      have n : W.valuation (f a.val) = 1 := a.2
      have nz := W.valuation.ne_zero_iff.mp (n.trans_ne one_ne_zero)
      exact IsUnit.of_mul_eq_one (⟨_,iv _ n⟩ : U) (Subtype.ext (mul_inv_cancel₀ nz))
    surj := fun a => by
      obtain ⟨b,c,n,e⟩ := frac a a.2
      exact ⟨(b,⟨c,n⟩),Subtype.ext e⟩
    exists_of_eq := fun {a b} e => ⟨1,by rw [inj (congrArg Subtype.val e)]⟩ }
  obtain ⟨a,h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x
    (show IsIntegral U x from m)
  rw [Submonoid.smul_def,Algebra.smul_def] at h
  exact ⟨a,a.2,RingHom.IsIntegralElem.of_comp (f := f.codRestrict D right)
    (g := D.subtype) h⟩

theorem clear_bounded [Finite G] (gal : Over ρ (fixedField k z))
    (ind : AlgebraicIndependent k z) (g : Gauss V W z) (incl : poly (scalar V N) z ≤ D)
    (m : x ∈ bounded ρ W) :
    ∃ a : MvPolynomial J V, W.valuation (atVars V z a) = 1 ∧ atVars V z a * x ∈ integralRing D := by
  let U := bounded ρ W ⊓ invariants ρ
  have i : x ∈ integralRing U := by
    have : Finite (bounded_stable (ρ := ρ) (W := W)).action.range :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    exact bounded_stable.integral inf_le_left rfl m
  apply integral_multiple (atVars V z) U D (atVars_inj _ ind)
      (fun a => ⟨(bounded_fixed (fixed_atVars gal a)).mpr (g.integral a),fixed_atVars gal _⟩)
      (fun a => incl ⟨a,rfl⟩) _ _ i
  · intro a n
    have e := fixed_atVars (V := V) gal a
    have f : (atVars V z a)⁻¹ ∈ invariants ρ := fun g => by rw [map_inv₀,e g]
    exact ⟨(bounded_fixed f).mpr (by rw [← W.valuation_le_one_iff,map_inv₀,n,inv_one]),f⟩
  intro x m
  exact g.fraction ((gal.fixed x).mp m.2) (bounded_le m.1)

theorem Tests.clear (t : Tests V z ρ D b W) [Finite G] (m : x ∈ bounded ρ W) :
    ∃ a : MvPolynomial J V, W.valuation (atVars V z a) = 1 ∧ atVars V z a * x ∈ integralRing D :=
  clear_bounded t.over t.ind t.gauss t.chart.le m

namespace Tests
variable (t : Tests V z ρ D b W) [Finite G]
include t

theorem difference [Infinite (IsLocalRing.ResidueField V)] {g : G} (ne : g ≠ 1) :
    ∃ x ∈ integralRing D, ∃ y ∈ integralRing D, ∃ f : MvPolynomial J V,
      MvPolynomial.map (IsLocalRing.residue V) f ≠ 0 ∧ (ρ g x - x) * y = atVars V z f := by
  obtain ⟨u,m,v⟩ := t.vertical.all (t.gauss.constants t.over.constants)
  have unit (h : G) : W.valuation (ρ h (ρ g u - u)) = 1 := by
    rw [map_sub,← RingAut.mul_apply,← map_mul]
    exact v _ _ (by simpa using ne)
  have nz : ρ g u - u ≠ 0 := by
    intro e
    have w := unit 1
    rw [e,map_zero,map_zero] at w
    exact zero_ne_one w
  have inv : (ρ g u - u)⁻¹ ∈ bounded ρ W :=
    bounded_iff.mpr fun h => (W.valuation_le_one_iff _).mp (by rw [map_inv₀,map_inv₀,unit,inv_one])
  obtain ⟨a,ha,x⟩ := t.clear m
  obtain ⟨b,hb,y⟩ := t.clear inv
  refine ⟨_,x,_,y,a*b,fun e => ?_,?_⟩
  · have w := (t.gauss.small _).mpr e
    rw [map_mul,map_mul,ha,hb,one_mul] at w
    exact lt_irrefl _ w
  rw [map_mul,fixed_atVars t.over a g,← mul_sub,map_mul (atVars V z),
    mul_mul_mul_comm,mul_inv_cancel₀ nz,mul_one]

end Tests

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
