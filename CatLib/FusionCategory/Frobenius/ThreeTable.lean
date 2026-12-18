/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:57:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StageGenerators
public import CatLib.FusionCategory.Frobenius.RankThreeOrbitArithmetic

/-! # Restricting an ambient action to a classified three-object table -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open RankThree
variable {S : ClosedSimpleClasses ℂ C} {m : Model}

structure ThreeTable (S : ClosedSimpleClasses ℂ C) (m : Model) where
  labels : Fin 3 ≃ {i : I // S.mem i}
  unit : (labels 0).val = fusionUnitClass ℂ
  mult : ∀ i j k, N (labels i).val.rep (labels j).val.rep (labels k).val.rep = table m i j k

namespace ThreeTable
theorem exists_table (S : ClosedSimpleClasses ℂ C)
    (rank : (univ.filter S.mem).card = 3) : ∃ m, Nonempty (ThreeTable S m) := by
  let := SimpleClass.fintype ℂ S.Category
  have size : Fintype.card (SimpleClass S.Category) = 3 := by
    rw [Fintype.card_congr S.simpleEquiv,Fintype.card_subtype]
    exact rank
  obtain ⟨m,e,he⟩ := rankThreePresentation size
  have u : e 0 = fusionUnitClass ℂ := by
    have h := (categoryTable_laws ℂ e).1 0 0
    rw [he,(table_laws m).2.1] at h
    by_contra ne
    simp [Equiv.symm_apply_eq,Ne.symm ne] at h
  refine ⟨m,⟨e.trans S.simpleEquiv,?_,?_⟩⟩
  · change (S.simpleEquiv (e 0)).val = _
    rw [u,S.unit_label]
  intro i j k
  rw [← he,categoryTable,S.multiplicity]
  rfl

variable (t : ThreeTable S m)
def atLabel (i : Fin 3) := (t.labels i).val
local notation "r" => t.atLabel

omit [Fintype (SimpleClass C)] in
theorem covers {a : I} (ha : S.mem a) : ∃ i, r i = a := by
  obtain ⟨i,h⟩ := t.labels.surjective ⟨a,ha⟩
  exact ⟨i,congrArg Subtype.val h⟩

theorem sum_labels {K : Type*} [AddCommMonoid K] (v : I → K) :
    ∑ a ∈ univ.filter S.mem, v a = ∑ i, v (r i) :=
  (sum_subtype _ (by simp : ∀ a, a ∈ univ.filter S.mem ↔ S.mem a) v).trans
    (t.labels.sum_comp (fun i => v i.val)).symm

theorem restrict {K : Type*} [Semiring K] (i j : Fin 3) (v : I → K) :
    ∑ k, (N (r i).rep (r j).rep k.rep : K) * v k =
      ∑ k, (table m i j k : K) * v (r k) := by
  rw [← sum_subset (subset_univ (univ.filter S.mem))
    (f := fun k => (N (r i).rep (r j).rep k.rep : K) * v k) (by
      intro k _ hk
      have z : N (r i).rep (r j).rep k.rep = 0 := by
        by_contra ne
        exact hk (mem_filter.mpr ⟨mem_univ _,(closed_labels S).mul (t.labels i).2 (t.labels j).2
          ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr ne))⟩)
      rw [z,Nat.cast_zero,zero_mul]),t.sum_labels]
  exact sum_congr rfl fun k _ => by rw [← t.mult]; rfl

theorem character (i j : Fin 3) :
    δ (r i) * δ (r j) = ∑ k, (table m i j k : ℂ) * δ (r k) :=
  (pivotalDimension_tensor ℂ p (r i).rep (r j).rep).symm.trans
    ((pivotalDimension_sum_simples ℂ p ((r i).rep ⊗ (r j).rep)).trans (t.restrict i j (δ)))

omit [Fintype (SimpleClass C)] in
theorem unit_value : δ (r 0) = 1 := by
  rw [show r 0 = fusionUnitClass ℂ from t.unit]
  exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)

def count (x : I) (i : Fin 3) := N (r i).rep x.rep x.rep

theorem count_zero (x : I) : t.count x 0 = 1 := by
  have e := congrArg (fun A : Matrix I I ℤ => A x x) (simpleFusionMatrix_unit (C := C) ℂ)
  simp only [Matrix.one_apply_eq] at e
  unfold count
  rw [show r 0 = fusionUnitClass ℂ from t.unit]
  exact_mod_cast (show (N (fusionUnitClass ℂ).rep x.rep x.rep : ℤ) = 1 from e)

theorem gram (x : I) (i j : Fin 3) :
    ∑ k : I, N (r j).rep x.rep k.rep * N (r i).rep k.rep x.rep =
      ∑ k, table m i j k * t.count x k := by
  have e := (Perron.assoc (r i) (r j) x x).symm.trans
    (t.restrict i j (fun k => Perron.N k x x))
  unfold Perron.N at e
  unfold count
  exact_mod_cast e

theorem diagonal (x : I) (i : Fin 3) :
    t.count x i ^ 2 ≤ ∑ k, table m i i k * t.count x k := by
  rw [← t.gram,pow_two]
  exact single_le_sum (f := fun k : I => N (r i).rep x.rep k.rep * N (r i).rep k.rep x.rep)
    (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem off_diagonal (x y : I) (ne : x ≠ y) (i : Fin 3) (self : table m i i 0 = 1) :
    t.count x i ^ 2 + (N (r i).rep x.rep y.rep)^2 ≤ ∑ k, table m i i k * t.count x k := by
  have sd : r i = fusionDualClass ℂ (r i) := by
    have h := fusionMultiplicity_unit ℂ (r i) (r i)
    have u : N (r i).rep (r i).rep (fusionUnitClass ℂ).rep = 1 := by
      rw [← t.unit]
      exact (t.mult i i 0).trans self
    by_contra diff
    rw [u,ite_eq_right diff] at h
    norm_num at h
  have rev := PrimeOrbit.dual_nat (r i) x y
  rw [← sd] at rev
  rw [← t.gram,← add_sum_erase _ _ (mem_univ x),pow_two]
  apply Nat.add_le_add_left
  have h := single_le_sum (f := fun k : I => N (r i).rep x.rep k.rep * N (r i).rep k.rep x.rep)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne.symm,mem_univ y⟩)
  rwa [rev,← pow_two] at h

end ThreeTable
end OrbitDegree
end CatLib.Frobenius.Tower
