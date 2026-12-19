/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:28:06 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperPrime

/-! # Unique internal decomposition into simple factors over sVec -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
/-- The base category is included in the generated join, so the empty
family factors sVec itself. -/
structure SFactorization (A : Sub) (s : Set (Sub)) : Prop where
  finite : s.Finite
  simple : ∀ P ∈ s, SSimple P
  commute : s.Pairwise fun P Q => P ≤ Q.centralizer
  generate : IsLUB (insert Z s) A

namespace SuperAction
variable (h : SuperAction r)
include h

theorem generated (A : Sub) (a : Z ≤ A) :
    IsLUB (insert Z {P : Sub | SSimple P ∧ P ≤ A}) A := by
  refine ⟨?_,fun T bound => ?_⟩
  · rintro _ (rfl|hp)
    · exact a
    · exact hp.2
  have b : Z ≤ T := bound (Set.mem_insert _ _)
  let R := A ⊓ T
  have rb : Z ≤ R := le_inf a b
  have gen := h.split (A := R) (T := A) inf_le_left
  have le : Z ≤ A ⊓ R.centralizer := le_inf a (centralizer_antitone le_top)
  rcases le.eq_or_lt with e|lt
  · rw [← e,sup_eq_left.mpr rb] at gen
    exact gen.le.trans inf_le_right
  obtain ⟨P,p,hp⟩ := exists_ssimple lt
  have pa : P ≤ A := hp.trans inf_le_left
  have pr : P ≤ R := le_inf pa (bound (Set.mem_insert_of_mem _ ⟨p,pa⟩))
  exact (p.1.not_ge ((le_inf pr (hp.trans inf_le_right)).trans (h.center_le R))).elim

theorem factors (A : Sub) (a : Z ≤ A) :
    SFactorization A {P : Sub | SSimple P ∧ P ≤ A} := by
  let : Finite (Sub) := finite_classes
  refine ⟨Set.toFinite _,fun _ e => e.1,?_,h.generated A a⟩
  intro P p Q q ne
  exact h.separates q.1 P p.1.1.le fun le =>
    ne ((p.1.2 Q q.1.1.le le).resolve_left q.1.1.ne').symm

theorem complete {A : Sub} {s : Set (Sub)} (fact : SFactorization A s) :
    s = {P : Sub | SSimple P ∧ P ≤ A} := by
  ext P
  refine ⟨fun hp => ⟨fact.simple _ hp,fact.generate.1 (Set.mem_insert_of_mem _ hp)⟩,fun ⟨p,le⟩ => ?_⟩
  by_contra bad
  have a : A ≤ P.centralizer := by
    apply fact.generate.2
    rintro T (rfl|ht)
    · exact centralizer_antitone le_top
    exact h.separates p T (fact.simple T ht).1.le fun lt =>
      bad ((((fact.simple T ht).2 P p.1.le lt).resolve_left p.1.ne').symm ▸ ht)
  exact p.1.not_ge (h.symmetric _ (le.trans a))

theorem unique (A : Sub) (a : Z ≤ A) : ∃! s : Set (Sub), SFactorization A s :=
  ⟨_,h.factors A a,fun _ f => h.complete f⟩

end SuperAction
end CatLib.Transitive
