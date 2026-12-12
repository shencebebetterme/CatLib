module

public import CatLib.TQFT.FusionTree
public import CatLib.TQFT.CutSystem

/-!
# Surface blocks in fusion tree coordinates

Cut `g` handles in the order of `allHandleSewing`. For every tuple of
edge colors, resolve the remaining genus-zero block along a tree with the
given leaves. Their direct sum is linearly equivalent to the original
block. This construction fixes a cut system throughout.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical DirectSum
namespace CatLib.ModularFunctor.FusionTree
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C]
local notation "Tree" => FreeMonoidalCategory C
local notation "obj" => FreeMonoidalCategory.projectObj (id : C → C)

section Word
variable [MonoidalCategory C]

/-- Evaluating the standard parenthesization yields exactly the ordered
tensor word ending in `𝟙_ C`. -/
theorem bracket_obj (L : List C) : obj (TensorWord.bracket L) = word L := by
  induction L with
  | nil => rfl
  | cons X L ih => exact congrArg (X ⊗ ·) ih

end Word

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]

/-- A genus-zero fusion tree has one incoming unit and ordered outgoing
leaves `L`. Its realization is independent of the auxiliary handle `H`. -/
def sphereEquiv (H : C) (L : List C) (A : Tree) (h : TensorWord.leaves A = L) :
    (space k A (𝟙_ C)) ≃ₗ[k] surfaceBlock H 0 L :=
  realize k A (𝟙_ C) ≪≫ₗ Linear.homCongr k (Iso.refl (𝟙_ C))
    (TensorWord.compare id (h.trans (TensorWord.leaves_bracket L).symm) ≪≫
      eqToIso (bracket_obj L))

/-- Changing the tree before sewing on the sphere leaves the state unchanged. -/
theorem changeTree_sphereEquiv (H : C) (L : List C) (A B : Tree)
    (h : TensorWord.leaves A = L) (l : TensorWord.leaves B = L) :
    changeTree k (𝟙_ C) (h.trans l.symm) ≪≫ₗ sphereEquiv k H L B l =
      sphereEquiv k H L A h := by
  ext x
  simp only [sphereEquiv, LinearEquiv.trans_apply, realize_changeTree,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.trans_hom,
    Category.assoc, TensorWord.compare_trans_assoc]

variable [Fintype (SimpleClass C)] [BraidedCategory C]
local notation "S" => SimpleClass C

/-- Resolve the full cut system, summing over the `g` handle colors
and all internal simple labels in each tree. -/
def surfaceEquiv (g : ℕ) (L : List C) (A : (Fin g → S) → Tree)
    (h : ∀ I, TensorWord.leaves (A I) = L ++ handleLabels I) :
    (⨁ I : Fin g → S, (space k (A I) (𝟙_ C) : Type _)) ≃ₗ[k] block k C g L :=
  DirectSum.congrLinearEquiv (fun I : Fin g → S =>
    sphereEquiv k (handle k C) _ (A I) (h I)) ≪≫ₗ allHandleSewing k C g L

/-- The right-associated tree gives coordinates without any choice of
bracketing or bases, `⨁ I, Tree(⟦L ++ cuts I⟧) ≃ₗ[k] V(g,L)`. -/
def standardSurfaceEquiv (g : ℕ) (L : List C) :
    (⨁ I : Fin g → S, (space k (TensorWord.bracket (L ++ handleLabels I)) (𝟙_ C) : Type _))
      ≃ₗ[k] block k C g L :=
  surfaceEquiv k g L (fun I => TensorWord.bracket (L ++ handleLabels I))
    (fun _ => TensorWord.leaves_bracket _)

end CatLib.ModularFunctor.FusionTree
