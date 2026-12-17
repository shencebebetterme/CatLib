/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:56:43 +08:00
-/
module

public import CatLib.GroupTheory.SoftCohomology

/-! # Surjectivity of alternation for finite abelian groups -/

@[expose] public section
noncomputable section
namespace CatLib
open groupCohomology CategoryTheory
universe u
variable {G A : Type u} [CommGroup G] [CommGroup A] {ω η : G → G → G → A}
namespace ScalarH3
variable [Finite G] (B : alternatingForms G A)

private theorem cross (f g : G →* G) :
    ∃ ω : G → G → G → A, IsAssociatorCocycle ω ∧ ∀ x y z,
      alt₃ ω x y z = B.val (g x) (g y) (f z) * B.val (g y) (g z) (f x) *
        B.val (g z) (g x) (f y) := by
  obtain ⟨b,t⟩ := AbelianThreeCocycle.alternating_commutator B.val B.property.1
  refine ⟨fun x y z => b (g y) (g x) (f z),?_,?_⟩
  · intro x y z w
    simp only [map_mul,MonoidHom.mul_apply]
    simp only [mul_left_comm,mul_comm]
  · intro x y z
    apply Additive.ofMul.injective
    simp only [alt₃_formula,t,MonoidHom.div_apply,ofMul_div,ofMul_mul]
    abel

/-- Each alternating tricharacter is the alternation of an associator.
On a cyclic summand the form vanishes. In a direct product the mixed
terms lift using a character-valued bicharacter. -/
theorem exists_lift : ∃ ω : G → G → G → A, IsAssociatorCocycle ω ∧
    ∀ x y z, alt₃ ω x y z = B.val x y z := by
  let P (f : G →* G) := ∃ ω : G → G → G → A, IsAssociatorCocycle ω ∧
    ∀ x y z, alt₃ ω x y z = B.val (f x) (f y) (f z)
  have unit : IsAssociatorCocycle (1 : G → G → G → A) := by intro a b c d; simp
  apply AbelianThreeCocycle.cyclicFactors P ⟨1,unit,by simp [alt₃_formula]⟩
  · rintro f g ⟨ω,h,p⟩ ⟨η,l,q⟩
    obtain ⟨u,r,s⟩ := cross B f g
    obtain ⟨v,a,b⟩ := cross B g f
    refine ⟨_,(h.mul l).mul (r.mul a),fun x y z => ?_⟩
    rw [IsAssociatorCocycle.alt_mul_apply,IsAssociatorCocycle.alt_mul_apply,
      IsAssociatorCocycle.alt_mul_apply,p,q,s,b]
    have c := B.property.2
    simp only [MonoidHom.mul_apply,map_mul]
    rw [c (g y) (g z) (f x),c (g z) (f x) (g y),c (g z) (g x) (f y),
      c (f y) (f z) (g x),c (f z) (g x) (f y),c (f z) (f x) (g y)]
    ac_rfl
  · intro V _ _ _ i p
    obtain ⟨w,hw⟩ := IsCyclic.exists_generator (α := V)
    refine ⟨1,unit,fun x y z => ?_⟩
    obtain ⟨a,ha⟩ := hw (p x)
    obtain ⟨b,hb⟩ := hw (p y)
    simp [alt₃_formula,← ha,← hb,B.property.1]

theorem alternation_surjective : Function.Surjective (alternation G A) := by
  intro B
  obtain ⟨ω,h,p⟩ := exists_lift B
  refine ⟨Multiplicative.ofAdd h.cohomologyClass,?_⟩
  rw [alternation_class]
  exact Subtype.ext (MonoidHom.ext fun x => MonoidHom.ext fun y => MonoidHom.ext fun z => p x y z)

/-- The cokernel of the soft inclusion is the group of alternating tricharacters. -/
def quotientEquiv : ScalarH3 G A ⧸ soft G A ≃* alternatingForms G A :=
  QuotientGroup.quotientKerEquivOfSurjective (alternation G A) alternation_surjective

end ScalarH3
end CatLib
