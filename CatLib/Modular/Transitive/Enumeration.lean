/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:13:30 +08:00
-/
module

public import CatLib.Modular.Transitive.Parameter
import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # Enumeration of the prime transitive ribbon categories -/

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

namespace Profile

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {s : RibbonStructure D} {z w : ℂ}
    (P : Profile r k z) (Q : Profile s k w)
    (hk : 3 ≤ k) (pr : (k+2).Prime)
include P Q

theorem same_labels_of_odd (odd : k % 2 = 1) (E : LinearBraidedEquivalence ℂ C D)
    (i : Fin (k/2+1)) :
    SimpleClass.mapEquivalence E.equiv.functor (P.label i) = Q.label i :=
  SimpleClass.eq_of_iso (SimpleClass.mapRepIso E.equiv.functor (P.label i) ≪≫
    (even_label_iso odd P.label Q.label P.table Q.table E.equiv i).some)

include hk pr in
theorem same_labels (E : LinearBraidedEquivalence ℂ C D) (i : Fin (k/2+1)) :
    SimpleClass.mapEquivalence E.equiv.functor (P.label i) = Q.label i := by
  have n := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  exact P.same_labels_of_odd Q (by omega) E i

include hk
theorem unique_of_odd (odd : k % 2 = 1) (E : LinearBraidedEquivalence ℂ C D)
    (t : ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z)) :
    z = w := by
  let i : Fin (k/2+1) := ⟨1,by omega⟩
  let F := E.equiv.functor
  let f := eqToIso (congrArg SimpleClass.rep (P.same_labels_of_odd Q odd E i).symm) ≪≫
    SimpleClass.mapRepIso F (P.label i)
  have a := s.θ.hom.naturality f.hom
  change f.hom ≫ s.θ.hom.app (F.obj (P.label i).rep) = s.θ.hom.app (Q.label i).rep ≫ f.hom at a
  have u : twistScalar ℂ r (P.label i) = twistScalar ℂ s (Q.label i) := by
    erw [← t,← twistScalar_smul_id ℂ r (P.label i),← twistScalar_smul_id ℂ s (Q.label i),
      Functor.map_smul,F.map_id,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id] at a
    have nz : f.hom ≠ 0 := fun e => id_nonzero _ (by simpa [e] using f.hom_inv_id.symm)
    exact smul_left_injective ℂ nz a
  rw [P.twist_eq,Q.twist_eq,inv_inj] at u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2 = w^2 from u) with h|h
  · exact h
  have b := P.primitive.pow_eq_one
  rw [h,(Nat.odd_iff.mpr (show (k+2)%2 = 1 by omega)).neg_pow,Q.primitive.pow_eq_one] at b
  norm_num at b

theorem equivalent_iff_of_odd (odd : k % 2 = 1) :
    (∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z)) ↔ z = w :=
  ⟨fun ⟨E,t⟩ => P.unique_of_odd Q hk odd E t,P.equivalent_of_odd Q hk odd⟩

include pr
theorem unique (E : LinearBraidedEquivalence ℂ C D)
    (t : ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z)) :
    z = w := by
  have n := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  exact P.unique_of_odd Q hk (by omega) E t

theorem equivalent_iff :
    (∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ Z, E.equiv.functor.map (r.θ.hom.app Z) = s.θ.hom.app (E.equiv.functor.obj Z)) ↔ z = w :=
  ⟨fun ⟨E,t⟩ => P.unique Q hk pr E t,P.equivalent Q hk pr⟩

end Profile

def Realized (k : ℕ) (z : ℂ) : Prop :=
  ∃ (C : Type 1) (_ : Category.{0} C) (_ : BraidedFusionCategory ℂ C)
    (r : RibbonStructure C) (_ : Fintype (SimpleClass C)), Nonempty (Profile r k z) ∧
    Action r ∧ Prime (⊤ : ClosedSimpleClasses ℂ C) ∧ ribbonTwistLevel r = k+2

private theorem realize {D : Type 1} [Category.{0} D] [FusionCategory ℂ D] [BraidedCategory D]
    (s : RibbonStructure D) (e : Fin (k/2+1) ≃ SimpleClass D) (u : e 0 = fusionUnitClass ℂ)
    (t : categoryTable ℂ e = evenTable k)
    (d : ∀ i, ribbonSimpleDimension s (e i) = (qdim k (evenWeight k i):ℂ))
    (b : ∀ i, twistScalar ℂ s (e i) = twist k (evenWeight k i))
    (hk : 3 ≤ k) (pr : (k+2).Prime) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Realized k (σ (phase k ^ 2)) := by
  have m (i j l : Fin (k/2+1)) := conjugate_fusionMultiplicity σ.toRingEquiv (e i).rep (e j).rep (e l).rep
  have a (i) := (Tadpole.conjugate_dim s σ.toRingEquiv (e i)).trans (congrArg σ (d i))
  have c (i) := (Tadpole.conjugate_twist s σ.toRingEquiv (e i)).trans (congrArg σ (b i))
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ D
  let := Fintype.ofEquiv _ e
  have table : categoryTable ℂ e = evenTable k := by
    rw [← t]
    funext i j l
    exact m i j l
  let P : Profile s k (σ (phase k ^ 2)) := ⟨e,u,table,σ,rfl,a,c⟩
  exact ⟨D,inferInstance,inferInstance,s,inferInstance,⟨P⟩,P.realizes hk pr⟩

/-- Every primitive root occurs, and only primitive roots occur. Together
with equivalent_iff this gives the complete parametrization in Theorem 6.4. -/
theorem realized_iff (hk : 3 ≤ k) (pr : (k+2).Prime) (z : ℂ) :
    Realized k z ↔ IsPrimitiveRoot z (k+2) := by
  constructor
  · rintro ⟨D,_,_,s,_,⟨P⟩,_⟩
    exact P.primitive
  intro p
  obtain ⟨σ,eq⟩ := (phase_primitive k).exists_aut p
  rw [← eq]
  exact realize (evenRibbon k) (evenLabels k) (evenLabels_zero k) (even_categoryTable k)
    (even_dim k) (even_twist k) hk pr σ

theorem parameter_count (hk : 3 ≤ k) (pr : (k+2).Prime) :
    {z | Realized k z}.ncard = k+1 := by
  have a : {z | Realized k z} = (primitiveRoots (k+2) ℂ : Set ℂ) := by
    ext z
    rw [Set.mem_ofPred_eq,realized_iff hk pr,Finset.mem_coe,mem_primitiveRoots pr.pos]
  rw [a,Set.ncard_coe_finset,Complex.card_primitiveRoots,Nat.totient_prime pr]
  omega

end CatLib.Transitive
