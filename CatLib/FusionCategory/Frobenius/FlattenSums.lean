/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:19:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedNorm
public import CatLib.FusionCategory.Frobenius.IntegralSums

/-! # Finite sums of presented objects

Flatten the two indices of a sum into one frame. Every matrix entry
of an inclusion or projection is zero or an entry of an identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts
variable {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame

variable {m : ℕ} {U : Fin m → C} (x : ∀ i, SumFrame L (U i))

abbrev Slot := Σ i, Fin (x i).size
abbrev index := (Fintype.equivFin (Slot x)).symm

def col (i : Slot x) := (x i.1).ι i.2 ≫ biproduct.ι U i.1
def row (i : Slot x) := biproduct.π U i.1 ≫ (x i.1).π i.2

theorem col_row (i j : Slot x) (hne : i ≠ j) : col x i ≫ row x j = 0 := by
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  simp only [col,row,Category.assoc]
  by_cases e : i = j
  · subst j
    rw [biproduct.ι_π_self_assoc,(x i).off _ _ (fun h => hne (by rw [h]))]
  · rw [biproduct.ι_π_ne_assoc U e,zero_comp,comp_zero]

theorem row_col : ∑ i, row x i ≫ col x i = 𝟙 (⨁ U) := by
  rw [Fintype.sum_sigma,← biproduct.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [col,row,Category.assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc ((x i).π _),← Preadditive.sum_comp,(x i).total,Category.id_comp]

def flatten : SumFrame L (⨁ U) where
  size := Fintype.card (Slot x)
  label i := (x (index x i).1).label (index x i).2
  ι i := col x (index x i)
  π i := row x (index x i)
  diag i := by simp only [col,row,Category.assoc,biproduct.ι_π_self_assoc,BlockFrame.diag]
  off i j hne := col_row x _ _ ((index x).injective.ne hne)
  total := (Fintype.sum_equiv (index x) _ (fun i => row x i ≫ col x i) fun _ => rfl).trans
    (row_col x)

variable (h : WordLattice p δ ar w a)

include h in
theorem col_le (i) : norm (x i) (flatten x) a w (biproduct.ι U i) ≤ 1 := by
  rw [norm_le_iff]
  intro u j
  simp only [BlockFrame.entry,flatten,row]
  generalize index x j = z
  obtain ⟨j,v⟩ := z
  by_cases e : i = j
  · subst j
    rw [biproduct.ι_π_self_assoc]
    simpa only [BlockFrame.entry,Category.id_comp] using
      (norm_le_iff _ _ a _ _).mp (identity (x i) h) u v
  · rw [biproduct.ι_π_ne_assoc U e,zero_comp,comp_zero]
    simp [Lattice.sizes,basisSize]

include h in
theorem row_le (i) : norm (flatten x) (x i) a w (biproduct.π U i) ≤ 1 := by
  rw [norm_le_iff]
  intro j u
  simp only [BlockFrame.entry,flatten,col,Category.assoc]
  generalize index x j = z
  obtain ⟨j,v⟩ := z
  by_cases e : j = i
  · subst j
    rw [biproduct.ι_π_self_assoc]
    simpa only [BlockFrame.entry,Category.id_comp] using
      (norm_le_iff _ _ a _ _).mp (identity (x i) h) v u
  · rw [biproduct.ι_π_ne_assoc U e,zero_comp,comp_zero]
    simp [Lattice.sizes,basisSize]

end SumFrame

namespace Presentations
variable (P : Presentations k L)
    (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w a)

include hw hδ hd h in
theorem hasSums : (sourceNorm P hw hδ hd h).HasSums := by
  intro m U
  let V := (eval P).obj ∘ U
  let x : ∀ i, SumFrame L (V i) := fun i => layout P (U i)
  let A : Obj P := tag P (⨁ V) (SumFrame.flatten x)
  let e : A ≅ ⨁ U := InducedCategory.isoMk ((eval P).mapBiproduct U).symm
  refine ⟨A,e,fun j => ?_,fun j => ?_⟩
  · change SumFrame.norm (x j) (SumFrame.flatten x) a w
      ((eval P).map (biproduct.ι U j ≫ e.inv)) ≤ 1
    have he : (eval P).map (biproduct.ι U j ≫ e.inv) = biproduct.ι V j := by
      rw [Functor.map_comp]
      change (eval P).map (biproduct.ι U j) ≫ ((eval P).mapBiproduct U).hom = _
      apply (cancel_mono ((eval P).mapBiproduct U).inv).mp
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Functor.mapBiproduct_inv]
      erw [biproduct.ι_desc]
    rw [he]
    exact SumFrame.col_le x h j
  · change SumFrame.norm (SumFrame.flatten x) (x j) a w
      ((eval P).map (e.hom ≫ biproduct.π U j)) ≤ 1
    have he : (eval P).map (e.hom ≫ biproduct.π U j) = biproduct.π V j := by
      rw [Functor.map_comp]
      change ((eval P).mapBiproduct U).inv ≫ (eval P).map (biproduct.π U j) = _
      rw [Iso.inv_comp_eq,Functor.mapBiproduct_hom]
      erw [biproduct.lift_π]
    rw [he]
    exact SumFrame.row_le x h j

end Presentations
end CatLib.Frobenius.FusionTree
