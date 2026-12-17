/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:29:21 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RegularColumns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossGram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.LargeBounds
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.EightBounds

/-! # Counting isomorphisms of the Hecke profile algebras

The assumptions here are the three generator tables and self-dualities
over an algebraically closed field. The rank-eight statement retains
the mixed rank as a parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions.Model
open CategoryTheory MonoidalCategory MonoidalLeftAction IntegralGram Matrix
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, Module.finrank k
      ((e j).rep ⟶ (e v).rep ⊗ (e (generator c)).rep) = rank24.N c v j)
    (r : Model) (A B : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (sb : IsSeparableAlgebraObject B.X)
    (oa : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = r.profile i)
    (ob : ∀ i, Module.finrank k ((e i).rep ⟶ B.X) = r.profile i)

include unit sd fusion sa sb oa in

/-- The mixed Gram matrix counts maps between arbitrary source and target profiles. -/
theorem hom_factor (s : Model)
    (target : ∀ i, Module.finrank k ((e i).rep ⟶ B.X) = s.profile i) :
    ∃ F : Matrix (Fin s.rank)
        (Fin (Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)))) ℤ,
      (∀ i j, 0 ≤ F i j) ∧ F * Fᵀ = r.crossGram s ∧ (∀ j, ∃ i, F i j ≠ 0) ∧
      Nonempty ((A ⟶ B) ≃ {j // IsUnitColumn F s.root j}) := by
  let := RightModules.finiteAbelian k B
  let := SimpleClass.fintype k (RightModules B.X)
  let := SimpleClass.fintype k C
  let ss := RightModules.semisimple_of_fusion k sb
  have cb : Module.finrank k (𝟙_ C ⟶ B.X) = 1 :=
    (Linear.homCongr k unit.symm (Iso.refl _)).finrank_eq.trans ((target 0).trans s.profile_unit)
  obtain ⟨g, ⟨u⟩, hg⟩ := s.pointed_action_of_algebra k e unit sd fusion B sb target
  apply MixedGram.regular_indexed_hom_factor k B sb cb g s.root u A sa (r.crossGram s)
  intro i j
  rw [moduleActionMatrix_expand k, ← e.sum_comp, Matrix.sum_apply, r.crossGram_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, oa v, s.product_of_action k e unit fusion ss g hg v i j]
  exact smul_eq_mul _ _

omit [IsAlgClosed k] in
include unit sa oa ob in
/-- Every map between algebras on a single profile is invertible. -/
theorem iso_hom : Nonempty ((A ≅ B) ≃ (A ⟶ B)) := by
  let := SimpleClass.fintype k C
  have ca : Module.finrank k (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr k unit.symm (Iso.refl _)).finrank_eq.trans ((oa 0).trans r.profile_unit)
  let same := (IsMultifusionCategory.semisimple (k := k) A.X).isoOfHomDimensions k
    (IsMultifusionCategory.semisimple (k := k) B.X) (by
      intro s
      obtain ⟨i, rfl⟩ := e.surjective s
      exact (oa i).trans (ob i).symm)
  exact ⟨MixedGram.isoHomEquiv k A B sa ca same⟩

include unit sd fusion sa sb oa ob

/-- The mixed Gram matrix counts the actual algebra isomorphisms. -/
theorem iso_factor :
    ∃ F : Matrix (Fin r.rank)
        (Fin (Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)))) ℤ,
      (∀ i j, 0 ≤ F i j) ∧ F * Fᵀ = r.leftGram ∧ (∀ j, ∃ i, F i j ≠ 0) ∧
      Nonempty ((A ≅ B) ≃ {j // IsUnitColumn F r.root j}) := by
  obtain ⟨F, pos, gram, dom, ⟨t⟩⟩ := r.hom_factor k e unit sd fusion A B sa sb oa r ob
  obtain ⟨u⟩ := r.iso_hom k e unit A B sa oa ob
  exact ⟨F, pos, gram, dom, ⟨u.trans t⟩⟩

/-- For each fixed profile of rank at least ten, two separable algebras
on that profile are isomorphic by exactly one algebra isomorphism. -/
theorem unique_iso_large (large : 10 ≤ r.rank) :
    Subsingleton (A ≅ B) ∧ Nonempty (A ≅ B) := by
  obtain ⟨F, pos, gram, _, ⟨t⟩⟩ := r.iso_factor k e unit sd fusion A B sa sb oa ob
  obtain ⟨force, le⟩ := r.large_bounds large
  obtain ⟨j, hj⟩ := force.apply F pos gram
  apply Nat.card_eq_one_iff_unique.mp
  rw [Nat.card_congr t]
  exact le_antisymm (le _ F pos gram) (Nat.card_pos_iff.mpr ⟨⟨⟨j, hj⟩⟩, inferInstance⟩)

/-- For each of the two rank-eight profiles the mixed rank determines
the number of isomorphisms, without a center computation. -/
theorem iso_count_eight (rank : r.rank = 8) :
    Finite (A ≅ B) ∧ EightBounds.Allowed
      (Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X))) (Nat.card (A ≅ B)) := by
  obtain ⟨F, pos, gram, dom, ⟨t⟩⟩ := r.iso_factor k e unit sd fusion A B sa sb oa ob
  have count := r.root_count_eight rank F pos gram dom
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at count
  refine ⟨Finite.of_equiv _ t.symm, ?_⟩
  rw [Nat.card_congr t]
  exact count

/-- A rank-eight profile admits an isomorphism exactly at mixed rank
six or eight. The two cases give two isomorphisms and one, respectively. -/
theorem iso_iff_eight (rank : r.rank = 8) :
    let n := Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X))
    Nonempty (A ≅ B) ↔ n = 6 ∨ n = 8 := by
  obtain ⟨ft, count⟩ := r.iso_count_eight k e unit sd fusion A B sa sb oa ob rank
  have pos : Nonempty (A ≅ B) ↔ 0 < Nat.card (A ≅ B) := by simp [Nat.card_pos_iff, ft]
  dsimp only
  rw [pos]
  unfold EightBounds.Allowed at count
  omega

end CatLib.MoritaClassification.Actions.Model
