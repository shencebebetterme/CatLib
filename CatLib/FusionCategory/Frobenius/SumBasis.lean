/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:20:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordLattice
public import CatLib.FusionCategory.Frobenius.BlockFrame

/-! # An orthonormal basis for morphisms between sums of words

The presentation is retained on each side. The index type records
two summands and then the coordinate inside their rectangular block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z U : C}
    {d : FusionTree I × FusionTree I → ℕ}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

abbrev SumFrame {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] (L : I → C) (X : C) := BlockFrame (fun x : FusionTree I => x.obj L) X

namespace SumFrame
variable (x : SumFrame L X) (y : SumFrame L Y)

abbrev Coord (d : FusionTree I × FusionTree I → ℕ) :=
  Σ i : Fin x.size, Σ j : Fin y.size, Fin (d (x.label i,y.label j))

def assemble (f : ∀ i j, (x.label i).obj L ⟶ (y.label j).obj L) : X ⟶ Y :=
  ∑ i, ∑ j, x.π i ≫ f i j ≫ y.ι j

theorem assemble_entry (f : X ⟶ Y) : assemble x y (x.entry y f) = f := by
  have he (i : Fin x.size) :
      (∑ j, x.π i ≫ x.entry y f i j ≫ y.ι j) = (x.π i ≫ x.ι i) ≫ f := by
    simp only [BlockFrame.entry,Category.assoc,← Preadditive.comp_sum,y.total,Category.comp_id]
  rw [assemble]
  simp_rw [he]
  rw [← Preadditive.sum_comp,x.total,Category.id_comp]

theorem entry_assemble (f : ∀ i j, (x.label i).obj L ⟶ (y.label j).obj L) (i j) :
    x.entry y (assemble x y f) i j = f i j := by
  simp only [BlockFrame.entry,assemble,Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [y.diag,Category.comp_id,← Category.assoc,x.diag,Category.id_comp]
    · intro u _ hu
      rw [y.off u j hu]
      simp
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    rw [← Category.assoc,x.off i u (Ne.symm hu),zero_comp]
  · simp

variable (a : Lattice k L d)

def coords : (X ⟶ Y) ≃ₗ[k] (Coord x y d → k) where
  toFun f t := (a _ _).equivFun (x.entry y f t.1 t.2.1) t.2.2
  invFun z := assemble x y (fun i j => (a _ _).equivFun.symm fun l => z ⟨i,j,l⟩)
  left_inv f := by
    refine Eq.trans (congrArg (assemble x y) ?_) (assemble_entry x y f)
    funext i j
    exact (a (x.label i) (y.label j)).equivFun.symm_apply_apply (x.entry y f i j)
  right_inv z := by
    funext t
    simp only [entry_assemble,LinearEquiv.apply_symm_apply]
  map_add' f g := by
    funext t
    simp [BlockFrame.entry,Preadditive.add_comp,Preadditive.comp_add]
  map_smul' c f := by
    funext t
    simp [BlockFrame.entry,Linear.smul_comp,Linear.comp_smul]

def basis : Basis (Coord x y d) k (X ⟶ Y) := Basis.ofEquivFun (coords x y a)

def norm (w : AbsoluteValue k ℝ≥0) (f : X ⟶ Y) := basisSize w (basis x y a) f

theorem norm_le_iff (f : X ⟶ Y) (r : ℝ≥0) :
    norm x y a w f ≤ r ↔ ∀ i j,
      a.sizes w (x.label i) (y.label j) (x.entry y f i j) ≤ r := by
  simp only [norm,basis,Lattice.sizes,basisSize,Finset.sup_le_iff,Finset.mem_univ,forall_const,
    Sigma.forall,Basis.ofEquivFun_repr_apply]
  rfl

end SumFrame
end CatLib.Frobenius.FusionTree
