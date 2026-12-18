/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:40:47 +08:00
-/
module

public import CatLib.FusionCategory.Transitive.Nondegenerate
public import CatLib.FusionCategory.ExactFactorization
public import CatLib.FusionCategory.Grading.MaximalSymmetric

/-! # Unique prime factors for categories with independent Perron dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ

/-- Minimal nontrivial fusion subcategories. Every subcategory in the
transitive setting is nondegenerate, so these are exactly the prime factors. -/
def Prime (S : Sub) : Prop := S ≠ V ∧ ∀ T ≤ S, T = V ∨ T = S

/-- Internal factorization records a family of pairwise centralizing prime
subcategories and the fusion subcategory they generate. -/
structure Factorization (S : Sub) (s : Set (Sub)) : Prop where
  finite : s.Finite
  prime : ∀ P ∈ s, Prime P
  commute : s.Pairwise fun A B => A ≤ B.centralizer
  generate : IsLUB s S

theorem finite_classes : Finite (Sub) :=
  Finite.of_injective (fun A : Sub => (A : Set (L))) SetLike.coe_injective

theorem exists_prime {S : Sub} (ne : S ≠ V) : ∃ P, Prime P ∧ P ≤ S := by
  let : Finite (Sub) := finite_classes
  let s : Set (Sub) := {P | P ≤ S ∧ P ≠ V}
  obtain ⟨P,hP,m⟩ := s.toFinite.exists_minimal (show s.Nonempty from ⟨S,le_rfl,ne⟩)
  refine ⟨P,⟨hP.2,fun T le => ?_⟩,hP.1⟩
  exact or_iff_not_imp_left.mpr fun n => le_antisymm le (m ⟨le.trans hP.1,n⟩ le)

namespace Independent
variable (h : Independent C)
include h

theorem perfect_prime {P : Sub} (p : Prime P) : P.adjoint = P := by
  apply (p.2 _ P.adjoint_le_self).resolve_left
  intro eq
  apply p.1
  apply le_antisymm _ (trivial_le _)
  intro i hi
  apply h.invertible
  apply (tensor_dual_trivial_iff_invertible (k := ℂ) i.rep).mp
  apply (trivial_property _).mp
  rw [← eq,property_adjoint]
  exact fun _ _ _ closed => closed _ ⟨i.rep,(P.simple_rep _).mpr hi,inferInstance,⟨Iso.refl _⟩⟩

theorem separates {P : Sub} (p : Prime P) (T : Sub) (n : ¬ P ≤ T) : T ≤ P.centralizer := by
  have common : T ⊓ P = V := (p.2 _ inf_le_right).resolve_right fun e =>
    n (e ▸ (inf_le_left : T ⊓ P ≤ T))
  apply (property_le_iff ..).mp
  rw [centralizer,centralizerClasses_property]
  have adj := congrArg property (h.perfect_prime p)
  rw [property_adjoint] at adj
  rw [← adj,braidedCentralizer_adjoint_eq_projective]
  exact fun _ ha _ hb => projective_of_unit_intersection (S := T) (T := P)
    (fun i hi hj => show (V).mem i from common ▸ (show (T ⊓ P).mem i from ⟨hi,hj⟩)) ha hb

theorem generated (S : Sub) : IsLUB {P : Sub | Prime P ∧ P ≤ S} S := by
  refine ⟨fun _ hP => hP.2,fun T bound => ?_⟩
  let A := S ⊓ T
  have decomp := h.split (S := A) (T := S) inf_le_left
  by_cases e : S ⊓ A.centralizer = V
  · rw [e,sup_eq_left.mpr A.trivial_le] at decomp
    exact decomp.le.trans inf_le_right
  obtain ⟨P,p,le⟩ := exists_prime e
  have a : P ≤ S := le.trans inf_le_left
  have b : P ≤ A := le_inf a (bound ⟨p,a⟩)
  have sm := le_inf b (le.trans inf_le_right)
  rw [(A.nondegenerate_iff_inf_centralizer).mp (h.nondegenerate A)] at sm
  exact (p.1 (le_antisymm sm P.trivial_le)).elim

theorem unique (S : Sub) : ∃! s : Set (Sub), Factorization S s := by
  let : Finite (Sub) := finite_classes
  refine ⟨{P | Prime P ∧ P ≤ S},⟨Set.toFinite _,fun _ e => e.1,?_,h.generated S⟩,?_⟩
  · intro A a B b ne
    exact h.separates b.1 A fun le => ne ((a.1.2 B le).resolve_left b.1.1).symm
  · intro s fact
    ext P
    refine ⟨fun hp => ⟨fact.prime _ hp,fact.generate.1 hp⟩,fun ⟨p,le⟩ => ?_⟩
    by_contra bad
    have a : S ≤ P.centralizer := fact.generate.2 fun T ht =>
      h.separates p T fun lt => bad ((((fact.prime T ht).2 P lt).resolve_left p.1).symm ▸ ht)
    exact p.1 (h.symmetric _ (le.trans a))

end Independent

end CatLib.Transitive
