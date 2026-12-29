/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:12:27 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenPrime

/-! # A primitive root parameter for the prime transitive categories -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
open Tadpole ClosedSimpleClasses
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}
local notation "Sub" => ClosedSimpleClasses ℂ C

variable {k : ℕ}
open Polynomial
set_option backward.isDefEq.respectTransparency false

/-- The parameter uses the inverse of the primitive root exp(2πi/(k+2)).
Its square determines the twist on weight two. -/
structure Profile (r : RibbonStructure C) (k : ℕ) (z : ℂ) where
  label : Fin (k/2+1) ≃ SimpleClass C
  unit : label 0 = fusionUnitClass ℂ
  table : categoryTable ℂ label = evenTable k
  σ : ℂ ≃ₐ[ℚ] ℂ
  phase_eq : σ (phase k ^ 2) = z
  dim : ∀ i, ribbonSimpleDimension r (label i) = σ (qdim k (evenWeight k i) : ℂ)
  spin : ∀ i, twistScalar ℂ r (label i) = σ (twist k (evenWeight k i))

variable {z w : ℂ}

theorem EvenData.profile [Fintype (SimpleClass C)] (M : EvenData r) :
    ∃ z, Nonempty (Profile r (ribbonTwistLevel r - 2) z) := by
  have big := M.large
  obtain ⟨σ,eq⟩ := phase_conjugate (k := ribbonTwistLevel r-2) (by omega) M.prime big M.char M.prim
  exact ⟨_,⟨⟨M.label,M.unit,by funext i j l; exact M.fusion i j l,σ,eq,
    fun i => (M.dim i).trans (phase_dimension eq i).symm,
    fun i => (M.twist i).trans (phase_twist eq i).symm⟩⟩⟩

theorem EvenData.parameter [Fintype (SimpleClass C)] (h : Action r) (a : Prime (⊤ : Sub)) :
    ∃ z, Nonempty (Profile r (ribbonTwistLevel r - 2) z) :=
  (h.even_data a).some.profile

namespace Profile
variable (P : Profile r k z)
include P

theorem primitive : IsPrimitiveRoot z (k+2) := by
  rw [← P.phase_eq]
  exact (phase_primitive k).map_of_injective P.σ.injective

theorem realizes [Fintype (SimpleClass C)] (hk : 3 ≤ k) (pr : (k+2).Prime) :
    Action r ∧ Prime (⊤ : Sub) ∧ ribbonTwistLevel r = k+2 :=
  even_prime_action r hk pr P.label P.unit P.table

theorem twist_eq (i : Fin (k/2+1)) :
    twistScalar ℂ r (P.label i) = (z ^ (i.val*(i.val+1)))⁻¹ := by
  have a : twist k (evenWeight k i) = ((phase k ^ 2) ^ (i.val*(i.val+1)))⁻¹ := by
    rw [twist,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_neg]
    simp only [evenWeight,Function.Embedding.coeFn_mk]
    push_cast
    congr 1
    rw [← div_div]
    ring
  rw [P.spin,a,map_inv₀,map_pow,P.phase_eq]

def alcove (odd : k % 2 = 1) : Alcove ℂ (k/2) C :=
  Alcove.ofTable odd P.label P.table

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {s : RibbonStructure D} (Q : Profile s k w)
include Q

theorem dim_eq (e : z = w) (i : Fin (k/2+1)) :
    ribbonSimpleDimension r (P.label i) = ribbonSimpleDimension s (Q.label i) := by
  have q := P.phase_eq.trans (e.trans Q.phase_eq.symm)
  rw [map_pow,map_pow] at q
  rw [P.dim,Q.dim,phase_qdim]
  simp only [map_div₀,map_sub,map_pow,map_inv₀]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with a|a
  · rw [a]
  rw [a,Odd.neg_pow (show Odd (2*i.val+1) from ⟨i.val,rfl⟩),inv_neg,inv_neg,
    neg_sub_neg,neg_sub_neg]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem equivalent_of_odd (hk : 3 ≤ k) (odd : k % 2 = 1) (e : z = w) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z) := by
  have a (i : Fin (k/2+1)) : twistScalar ℂ r (P.label i) = twistScalar ℂ s (Q.label i) := by
    rw [P.twist_eq,Q.twist_eq,e]
  obtain ⟨E,_,t⟩ := (P.alcove odd).ribbon r (Q.alcove odd) s (by omega) (P.dim_eq Q e) a
  exact ⟨E,t⟩

theorem equivalent (hk : 3 ≤ k) (pr : (k+2).Prime) (e : z = w) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z) := by
  have n := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  exact P.equivalent_of_odd Q hk (by omega) e

end Profile

end CatLib.Transitive
