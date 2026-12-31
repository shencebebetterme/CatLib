/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:32:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualCoordinates

/-! # Normality of the reduced principal charts -/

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

open IsLocalRing

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem integral_rational [IsIntegrallyClosed D] (h : x ∈ integralRing D)
    {a b : N} (ha : a ∈ D) (hb : b ∈ D) (n : b ≠ 0) (e : x*b=a) : x ∈ D := by
  let l : FractionRing D →+* N := IsFractionRing.lift D.subtype_injective
  let j := algebraMap D (FractionRing D)
  have lj : l.comp j = D.subtype := RingHom.ext (IsFractionRing.lift_algebraMap D.subtype_injective)
  let z := j ⟨a,ha⟩ / j ⟨b,hb⟩
  have v : l z = x := by
    rw [show l z = l (j ⟨a,ha⟩) / l (j ⟨b,hb⟩) from map_div₀ l _ _,
      ← RingHom.comp_apply,← RingHom.comp_apply,lj]
    exact (div_eq_iff n).mpr e.symm
  have i : IsIntegral D z := RingHom.IsIntegralElem.of_map (f := j) l.injective (by
    rw [lj,v]; exact h)
  obtain ⟨c,m⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral i
  have u := congrArg l m
  change (l.comp j) c = _ at u
  rw [lj,v] at u
  exact u ▸ c.2

theorem parameters_normal {b : MvPolynomial J k}
    (p : Parameters (algebraMap k N) z D b) : IsIntegrallyClosed D := by
  let _ := p.map.toAlgebra
  have := p.localization
  exact isIntegrallyClosed_of_isLocalization D _
    (powers_le_nonZeroDivisors_of_noZeroDivisors p.nz)

def reduce (h : D ≤ W.toSubring) : D →+* ResidueField W :=
  (residue W).comp (Subring.inclusion h)

theorem reduce_eq (h : D ≤ W.toSubring) (x : D) : reduce h x = residue W ⟨_,h x.2⟩ := rfl

theorem reduce_poly (g : Gauss V W z) (p : Parameters (scalar V N) z D b)
    (h : D ≤ W.toSubring) (c) :
    let _ := g.above.embed.toAlgebra
    reduce h (p.map c) = aeval (atResidue g.vars) (MvPolynomial.map (residue V) c) := by
  intro _
  rw [← g.above.reduced]
  exact congrArg (residue W) (Subtype.ext (g.above.val g.vars c).symm)

variable (g : Gauss V W z) (p : Parameters (scalar V N) z D b) (h : D ≤ W.toSubring)
include g p

theorem reduced_parameters :
    let _ := g.above.embed.toAlgebra
    Parameters (algebraMap (ResidueField V) (ResidueField W)) (atResidue g.vars)
      (reduce h).range (MvPolynomial.map (residue V) b) := by
  let _ := g.above.embed.toAlgebra
  intro _
  let P := poly (algebraMap (ResidueField V) (ResidueField W)) (atResidue g.vars)
  have le : P ≤ (reduce h).range := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨c,rfl⟩ := MvPolynomial.map_surjective (residue V) residue_surjective c
    exact ⟨_,reduce_poly g p h c⟩
  have r (c) : reduce h (p.map c) ∈ P :=
    ⟨_,(reduce_poly g p h c).symm⟩
  obtain ⟨u,e,a⟩ := p.unit
  let d : Dˣ := ⟨p.map b,⟨_,a.inv⟩,Subtype.ext (show eval₂Hom _ _ b * (u⁻¹).val = 1 by
    rw [← e,Units.mul_inv]),Subtype.ext (show (u⁻¹).val * eval₂Hom _ _ b = 1 by
    rw [← e,Units.inv_mul])⟩
  refine ⟨(g.above.gauss_iff g.vars).mp g,le,Units.map (reduce h).toMonoidHom d,reduce_poly g p h b,
    le,r b,⟨_,rfl⟩,?_⟩
  rintro _ ⟨c,rfl⟩
  obtain ⟨n,f,w⟩ := a.clear _ c.2
  have v : p.map f = d.val ^ n * c := by
    apply Subtype.ext
    change eval₂Hom _ _ f = eval₂Hom _ _ b ^ n * c.val
    rw [← e,w]
  refine ⟨n,?_⟩
  have m := r f
  rw [v,map_mul,map_pow] at m
  exact m

theorem reduced_normal : IsIntegrallyClosed (reduce h).range :=
  let _ := g.above.embed.toAlgebra
  parameters_normal (reduced_parameters g p h)

omit g p in
theorem reduce_integral {x : W} (m : x.val ∈ integralRing D) :
    residue W x ∈ integralRing (reduce h).range := by
  have i : (Subring.inclusion h).IsIntegralElem x :=
    RingHom.IsIntegralElem.of_map W.subtype_injective m
  exact RingHom.IsIntegralElem.of_comp (f := (reduce h).rangeRestrict)
    (g := (reduce h).range.subtype) (i.map (residue W))

theorem residual_fraction (m : x ∈ fixedField k z) (w : x ∈ W) :
    ∃ a ∈ (reduce h).range, ∃ d ∈ (reduce h).range, d ≠ 0 ∧ residue W ⟨x,w⟩ * d = a := by
  obtain ⟨c,d,n,e⟩ := g.fraction m w
  refine ⟨_,⟨p.map c,rfl⟩,_,⟨p.map d,rfl⟩,?_,?_⟩
  · rw [reduce_eq,Ne,residue_eq_zero_iff,W.valuation_lt_one_iff]
    exact not_lt_of_ge n.ge
  rw [reduce_eq,reduce_eq,← map_mul]
  exact congrArg (residue W) (Subtype.ext e)

include h in
theorem approximate {r : N} (m : x ∈ fixedField k z) (w : x ∈ W)
    (i : r ∈ integralRing D) (e : W.valuation (x-r) < 1) :
    ∃ d ∈ D, W.valuation (x-d) < 1 := by
  have := reduced_normal g p h
  obtain ⟨_,a,_,d,n,t⟩ := residual_fraction g p h m w
  have eq : residue W ⟨x,w⟩ = residue W ⟨_,int_le h i⟩ := by
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,W.valuation_lt_one_iff]
    exact e
  have j : residue W ⟨x,w⟩ ∈ integralRing (reduce h).range := by
    rw [eq]
    exact reduce_integral h i
  obtain ⟨c,u⟩ := integral_rational j a d n t
  rw [reduce_eq,eq_comm,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
    W.valuation_lt_one_iff] at u
  exact ⟨c,c.2,u⟩

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
