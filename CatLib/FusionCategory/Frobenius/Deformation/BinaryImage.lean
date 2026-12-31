/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:44:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BinarySpan

/-! # Finite triangles in positive characteristic and rank at most two
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

namespace Binary
variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
open Module
abbrev Words := FreeGroup (Fin 2)

def peripheral {A : Type} [Monoid A] (L : Words →* A) : Prop :=
  IsOfFinOrder (L (FreeGroup.of 0)) ∧ IsOfFinOrder (L (FreeGroup.of 1)) ∧
    IsOfFinOrder (L (FreeGroup.of 0 * FreeGroup.of 1))

theorem finite_of_stable {A : Type} [Monoid A] {L : Words →* A} {S : Set A}
    (u : peripheral L) (f : S.Finite) (one : 1 ∈ S)
    (h : ∀ x ∈ S, L (FreeGroup.of 0) * x ∈ S ∧ L (FreeGroup.of 1) * x ∈ S) :
    (range L).Finite := by
  have e (g : Words) : ∀ x ∈ S, L g * x ∈ S := by
    induction g using FreeGroup.induction_on with
    | one => simp
    | of i =>
      intro x hx
      fin_cases i
      · exact (h x hx).1
      exact (h x hx).2
    | mul a b i j =>
      intro x hx
      rw [map_mul,mul_assoc]
      exact i _ (j x hx)
    | inv_of j i =>
      have t : IsOfFinOrder (L (FreeGroup.of j)) := by
        fin_cases j
        · exact u.1
        exact u.2.1
      obtain ⟨_|n,p,m⟩ := isOfFinOrder_iff_pow_eq_one.mp t
      · omega
      have a : L (FreeGroup.of j)⁻¹ = L (FreeGroup.of j)^n := by
        apply ((Group.isUnit _).map L (x := FreeGroup.of j)).mul_right_inj.mp
        rw [← map_mul,mul_inv_cancel,map_one,← pow_succ',m]
      rw [a]
      intro x hx
      clear m p a
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ',mul_assoc]; exact i _ ih
  exact f.subset (range_subset_iff.mpr fun g => by simpa using e g 1 one)

variable [IsAlgClosed K] [Algebra (ZMod ℓ) K]

theorem det_constant {M : Type} [Field M] {n : ℕ} [Algebra (ZMod n) M]
    {X : Pair M} (h : IsOfFinOrder X) : IsIntegral (ZMod n) X.det := by
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  apply IsIntegral.of_pow p
  rw [← Matrix.det_pow,e,Matrix.det_one]
  exact isIntegral_one

include ℓ in
theorem matrices_finite (L : MRep Words (Fin 2) K) (u : peripheral L) : (range L).Finite := by
  let X := L (FreeGroup.of 0)
  let Y := L (FreeGroup.of 1)
  let P : Set K := {X.trace,Y.trace,(X*Y).trace,X.det,Y.det}
  have p : P.Finite := by simp [P]
  have := p.to_subtype
  let E := IntermediateField.adjoin (ZMod ℓ) P
  have xy : IsOfFinOrder (X*Y) := by rw [show X*Y = _ from (map_mul L _ _).symm]; exact u.2.2
  have : FiniteDimensional (ZMod ℓ) E := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    simp only [P,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact trace_torsion u.1
    · exact trace_torsion u.2.1
    · exact trace_torsion xy
    · exact det_constant u.1
    · exact det_constant u.2.1)
  let F := E.toSubfield
  have m (x : K) (a : x ∈ P) : x ∈ F := IntermediateField.subset_adjoin _ _ a
  have : Finite F := Module.finite_of_finite (ZMod ℓ) (M := E)
  let S := Submodule.span F ({1,X,Y,X*Y} : Set (Pair K))
  have : Module.Finite F S := Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))
  refine finite_of_stable u (S := S) (finite_coe_iff.mp (Module.finite_of_finite F (M := S)))
    (Submodule.subset_span (by simp)) ?_
  exact stable (m _ (by simp [P])) (m _ (by simp [P])) (m _ (by simp [P]))
    (m _ (by simp [P])) (m _ (by simp [P]))

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem map_finite_order {A B : Type} [Monoid A] [Monoid B] (f : A →* B)
    {x : A} (u : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp u
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,by rw [← map_pow,e,map_one]⟩

theorem peripheral.map {A B : Type} [Monoid A] [Monoid B] {L : Words →* A} (u : peripheral L)
    (f : A →* B) : peripheral (f.comp L) :=
  ⟨map_finite_order f u.1,map_finite_order f u.2.1,map_finite_order f u.2.2⟩

include ℓ in
theorem low_rank (ρ : Representation K Words V) (u : peripheral ρ) (d : finrank K V ≤ 2) :
    (range ρ).Finite := by
  let W := Fin (2-finrank K V) → K
  let π := ρ.prod (Representation.trivial K Words W)
  have e : finrank K (V × W) = 2 := by
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]; omega
  let v := LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq K (V × W) e)
  have m (x) (t : IsOfFinOrder (ρ x)) : IsOfFinOrder (π x) := by
    obtain ⟨n,p,h⟩ := isOfFinOrder_iff_pow_eq_one.mp t
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,?_⟩
    rw [← map_pow]
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change (ρ (x ^ n) a,b) = (a,b)
    rw [map_pow,h,End.one_apply]
  have t : peripheral π := ⟨m _ u.1,m _ u.2.1,m _ u.2.2⟩
  have f := matrices_finite (ℓ := ℓ) _ (t.map v.toMonoidHom)
  let r (A : Pair K) := (LinearMap.fst K V W) ∘ₗ v.symm A ∘ₗ (LinearMap.inl K V W)
  apply (f.image r).subset
  rintro _ ⟨g,rfl⟩
  refine ⟨_,mem_range_self g,?_⟩
  change r (v (π g)) = ρ g
  unfold r
  rw [v.symm_apply_apply]
  rfl

end Binary

end CatLib.Frobenius.Deformation
