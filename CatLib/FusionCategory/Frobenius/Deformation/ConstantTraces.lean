/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:42:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TraceSeparation

/-! # Algebraic traces over a finite field

The ambient group need not be finitely generated. The conclusion
is finiteness on the image of any finitely generated group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) K]

omit [Group H] in
/-- All constants of a finitely generated ring are distinguished
at a single closed point. -/
theorem finite_constants (A : Subalgebra (ZMod ℓ) K) [Algebra.FiniteType (ZMod ℓ) A]
    (f : H → K) (m : ∀ i, f i ∈ A) (a : ∀ i, IsIntegral (ZMod ℓ) (f i)) :
    (range f).Finite := by
  obtain ⟨p,b⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing (ZMod ℓ) (A ⧸ p)
  have := Module.finite_of_finite (ZMod ℓ) (M := A ⧸ p)
  let lift : range f → A := fun x => ⟨x.val,by obtain ⟨i,e⟩ := x.property; rw [← e]; exact m i⟩
  have h (x : range f) : IsIntegral (ZMod ℓ) (lift x) := by
    apply (isIntegral_algHom_iff A.val Subtype.val_injective).mp
    obtain ⟨i,e⟩ := x.property
    change IsIntegral (ZMod ℓ) x.val
    rw [← e]; exact a i
  apply finite_coe_iff.mp
  apply Finite.of_injective ((Ideal.Quotient.mk p) ∘ lift)
  intro x y e
  by_contra n
  have ne : lift x - lift y ≠ 0 :=
    sub_ne_zero.mpr (fun w => n (Subtype.ext (congrArg A.val w)))
  have k := (((h x).sub (h y)).isUnit ne).map (Ideal.Quotient.mk p)
  exact k.ne_zero ((map_sub _ _ _).trans (sub_eq_zero.mpr e))

variable [Group.FG H]

theorem letter_ring (f : MRep H D K) (A : Subalgebra (ZMod ℓ) K)
    (m : ∀ i, encode f i ∈ A) (h : H) (i j : D) : f h i j ∈ A := by
  have a : h ∈ Submonoid.closure (range (Subtype.val : letters H → H)) := by
    rw [generates]; trivial
  induction a using Submonoid.closure_induction generalizing i j with
  | mem _ t =>
    obtain ⟨l,rfl⟩ := t
    exact m (l,i,j)
  | one => rw [map_one,Matrix.one_apply]; split <;> simp
  | mul g h _ _ u v =>
    rw [map_mul,Matrix.mul_apply]
    exact A.sum_mem fun k _ => mul_mem (u i k) (v k j)

theorem finite_shifted_trace (f : MRep H D K) (M : Matrix D D K)
    (t : ∀ g, IsIntegral (ZMod ℓ) (f g * M).trace) :
    (range fun g => (f g * M).trace).Finite := by
  let q : Indices H D ⊕ (D × D) → K := Sum.elim (encode f) (fun i => M i.1 i.2)
  let A := Algebra.adjoin (ZMod ℓ) (range q)
  have : Algebra.FiniteType (ZMod ℓ) A := Algebra.FiniteType.adjoin_of_finite (finite_range _)
  have m := letter_ring f A (fun i => Algebra.subset_adjoin (mem_range_self (f := q) (Sum.inl i)))
  refine finite_constants A _ (fun g => ?_) t
  apply A.sum_mem
  intro i _
  change (f g * M) i i ∈ A
  rw [Matrix.mul_apply]
  exact A.sum_mem fun j _ => mul_mem (m g i j)
    (Algebra.subset_adjoin (mem_range_self (f := q) (Sum.inr (j,i))))

variable [FiniteDimensional K V] [IsAlgClosed K]

theorem finite_of_algebraic (s : ρ.IsIrreducible)
    (t : ∀ g, IsIntegral (ZMod ℓ) (LinearMap.trace K V (ρ g))) (j : H →* G) :
    (range (ρ.comp j)).Finite := by
  let b := Module.finBasis K V
  let f := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  have m (g h : G) : LinearMap.trace K V (ρ (g*h)) = (f g * f h).trace := by
    rw [← map_mul]
    exact LinearMap.trace_eq_matrix_trace K b _
  apply finite_of_translates s
  intro g
  simp only [m]
  exact finite_shifted_trace (ℓ := ℓ) (f.comp j) (f g) fun x =>
    (m (j x) g) ▸ t (j x * g)

end CatLib.Frobenius.Deformation
