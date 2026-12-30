/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:05 +08:00
-/
module

public import CatLib.Classification.Categorifications
public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
import Mathlib.Tactic.ComputeDegree

/-! # Counting tensor equivalence classes at the Perron dimension

For each fusion rule the fiber at its Perron dimension is exactly
the quotient of its pseudo-unitary realizations. The disjoint union
counts the pseudo-unitary members of a specified family.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v u' v' w

namespace FusionTable.Realization

section Counts

open Polynomial

variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

/-- An integer Perron dimension makes every realization pseudo-unitary. -/
theorem tensor_count_nat {a : ℕ} (eq : t.globalFPDim = a) :
    Nat.card (Quotient (tensorSetoid.{u,v} ℂ h)) =
      Nat.card (DimensionFiber.{u,v} h (t.globalFPDim : ℂ)) := by
  symm
  refine Nat.card_congr (Equiv.subtypeUnivEquiv ?_)
  intro x
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  let := SimpleClass.fintype ℂ P.C
  apply P.pseudoUnitary_iff.mp
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  exact ⟨a,by rw [P.globalFPDim,eq];norm_cast⟩

/-- A real quadratic dimension has exactly two roots in its orbit.
The finite field test is a certificate for the minimal polynomial. -/
theorem tensor_count_quadratic (galois : ∀ R : Realization.{u,v} ℂ h,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (R.conjugate σ.toRingEquiv).C)
    (a b d : ℕ)
    (eq : t.globalFPDim = a + b * Real.sqrt d) (p : ℕ) [Fact p.Prime]
    (test : ∀ x : ZMod p,
      x^2 + (-(2 * (a:ZMod p)) * x + ((a:ZMod p)^2 - (b:ZMod p)^2*d)) ≠ 0) :
    Nat.card (Quotient (tensorSetoid.{u,v} ℂ h)) =
      2 * Nat.card (DimensionFiber.{u,v} h
        (t.globalFPDim : ℂ)) := by
  let M : ℤ[X] := X^2 + (-Polynomial.C (2 * (a:ℤ)) * X + Polynomial.C ((a:ℤ)^2 - (b:ℤ)^2*d))
  have mon : M.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have deg : M.natDegree = 2 := by unfold M; compute_degree!
  have irr : Irreducible M := by
    apply irreducible_small_mod_prime mon p (by rw [deg]; decide)
    intro x
    simp only [M,eval₂_add,eval₂_neg,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul]
    simpa using test x
  have root : aeval (t.globalFPDim : ℂ) M = 0 := by
    have sq : (Real.sqrt d:ℂ)^2 = d := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
    simp only [M,eq,map_add,map_mul,map_neg,map_pow,aeval_C,aeval_X,map_ofNat]
    push_cast
    linear_combination (b:ℂ)^2 * sq
  rw [tensor_count_perron mon irr root galois,deg]

/-- A recognition theorem by a single model also counts the entire
pseudo-unitary fiber. Neither a pivot nor a braiding is required. -/
theorem pseudoUnitaryCount_eq_one (P : Realization.{1,0} ℂ h)
    (criterion : ∀ Q : Realization.{1,0} ℂ h,
      IsPseudoUnitary Q.C ↔ TensorCategory.IsTensorEquivalent ℂ Q.C P.C) :
    pseudoUnitaryCount h = 1 := by
  have pos : IsPseudoUnitary P.C :=
    (criterion P).mpr ((tensorSetoid_iff P P).mp ((tensorSetoid ℂ h).refl P))
  have eq (x : DimensionFiber.{1,0} h (t.globalFPDim : ℂ)) :
      x.val = Quotient.mk _ P := by
    obtain ⟨x,e⟩ := x
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound ((tensorSetoid_iff Q P).mpr ((criterion Q).mp (Q.pseudoUnitary_iff.mpr e)))
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((eq x).trans (eq y).symm)⟩,
      ⟨⟨Quotient.mk _ P, P.pseudoUnitary_iff.mp pos⟩⟩⟩

open scoped IntermediateField in
/-- A prime number of tensor classes and a nonrational global Perron
dimension force a unique pseudo-unitary class. -/
theorem pseudoUnitaryCount_one_of_prime (P : Realization ℂ h)
    (galois : ∀ R : Realization.{1,0} ℂ h,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (R.conjugate σ.toRingEquiv).C)
    (irrational : ¬ IsWeaklyIntegralFusion (C := P.C) ℂ)
    (prime : Nat.Prime (Nat.card (Quotient (tensorSetoid.{1,0} ℂ h)))) :
    pseudoUnitaryCount h = 1 := by
  have factor := tensor_count_field P galois
  have dvd : Module.finrank ℚ ℚ⟮(t.globalFPDim : ℂ)⟯ ∣
      Nat.card (Quotient (tensorSetoid.{1,0} ℂ h)) := ⟨_,factor⟩
  rcases (Nat.dvd_prime prime).mp dvd with one|eq
  · have mem := IntermediateField.mem_adjoin_simple_self ℚ (t.globalFPDim : ℂ)
    rw [IntermediateField.finrank_eq_one_iff.mp one, IntermediateField.mem_bot] at mem
    obtain ⟨q,eq⟩ := mem
    apply (irrational ?_).elim
    refine (rational_globalFPDim_iff_over ℂ).mp ⟨q,?_⟩
    rw [P.globalFPDim]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    simpa using eq.symm
  rw [eq] at factor
  exact Nat.eq_of_mul_eq_mul_left prime.pos (factor.symm.trans (Nat.mul_one _).symm)

end Counts


variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
  {a d} (h : t.Laws a d)

theorem classDimension_resize (x : Quotient (tensorSetoid.{max u w,max v w,w} k h)) :
    classDimension (tensorClassesResize.{u,v,u',v'} k h x) = classDimension x := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  exact (resize_equivalent.{u',v'} P).globalDim_eq

def dimensionFiberResize (z : k) :
    DimensionFiber.{max u w,max v w,w} h z ≃ DimensionFiber.{max u' w,max v' w,w} h z :=
  (tensorClassesResize.{u,v,u',v'} k h).subtypeEquiv fun x => by
    rw [classDimension_resize.{u,v,u',v'}]

end FusionTable.Realization

namespace FusionModel

def pseudoUnitaryCount (W : FusionModel.{u,v,0} ℂ → Prop) : ℕ :=
  Nat.card (Quotient (tensorRelation (fun P => W P ∧ IsPseudoUnitary P.carrier)))

end FusionModel

namespace FusionTable.Entry

variable {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    {W : FusionModel.{u,v,0} ℂ → Prop} (cover : ∀ P, W P ↔ Supported rows P)

/-- Only the intrinsic dimension is prescribed, independently of any
pivotal choice in the realization. -/
def pseudoUnitaryClasses :
    Quotient (FusionModel.tensorRelation (fun P => W P ∧ IsPseudoUnitary P.carrier)) ≃
      Σ i, Realization.DimensionFiber.{u,v} (rows i).laws ((rows i).table.globalFPDim : ℂ) := by
  let B i := {P : Realization.{u,v} ℂ (rows i).laws // IsPseudoUnitary P.C}
  let V (P : FusionModel.{u,v,0} ℂ) := W P ∧ IsPseudoUnitary P.carrier
  let f (i) (P : B i) : Subtype V :=
    ⟨⟨P.val.C⟩,(cover _).mpr ⟨i,⟨P.val.identification⟩⟩,P.property⟩
  refine Equiv.trans ?_ (Equiv.sigmaCongrRight
    (fun i => Realization.pseudoUnitaryClasses (rows i).laws))
  refine quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl) ?_ ?_
  · intro i j P Q e
    exact sep i j (relabels_of_tensor P.val Q.val
      ((tensorFamilySetoid_iff ℂ (fun P : Subtype V => P.val.carrier) _ _).mp e))
  · intro P
    obtain ⟨i,⟨d⟩⟩ := (cover _).mp P.property.1
    exact ⟨i,⟨⟨P.val.carrier,d⟩,P.property.2⟩,(FusionModel.tensorRelation V).refl P⟩

include sep cover in
theorem pseudoUnitaryCount_eq_sum [Fintype ι] :
    FusionModel.pseudoUnitaryCount W = ∑ i, Realization.pseudoUnitaryCount (rows i).laws := by
  let := fun i => (rows i).finite_tensor.{1,0}
  let e := (pseudoUnitaryClasses rows sep cover).trans
    (Equiv.sigmaCongrRight fun i => Realization.dimensionFiberResize.{u,v,1,0}
      (rows i).laws ((rows i).table.globalFPDim : ℂ))
  unfold FusionModel.pseudoUnitaryCount Realization.pseudoUnitaryCount
  rw [Nat.card_congr e,Nat.card_sigma]

end FusionTable.Entry
end CatLib
