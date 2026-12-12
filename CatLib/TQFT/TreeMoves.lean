module

public import CatLib.TQFT.FusionTree
public import CatLib.TQFT.FusionMoves

/-!
# Local changes of a fusion tree

One rotation of a binary tree is the categorical `F`-move on the middle
edge, after resolving each subtree. Exchanging the children of a vertex
requires only the `R`-move at that vertex. The child states are unchanged.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.ModularFunctor.FusionTree
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "Tree" => FreeMonoidalCategory C
local notation "obj" => FreeMonoidalCategory.projectObj (id : C → C)

/-- A single rotation `((A B) D) → (A (B D))` is the `F`-move when the
common subtrees have been sewn and the middle edge remains exposed. -/
theorem changeTree_fMove (A B D : Tree) (T : C) (x : space k ((A ⊗ B) ⊗ D) T)
    (h : TensorWord.leaves ((A ⊗ B) ⊗ D) = TensorWord.leaves (A ⊗ (B ⊗ D)) :=
      by simp only [TensorWord.leaves_tensor, List.append_assoc]) :
    (rightChannels k (obj A) (obj B ⊗ obj D) T).symm
        (realize k (A ⊗ (B ⊗ D)) T (changeTree k T h x)) =
      fMove k (obj A) (obj B) (obj D) T
        ((leftChannels k (obj A ⊗ obj B) (obj D) T).symm
          (realize k ((A ⊗ B) ⊗ D) T x)) := by
  rw [realize_changeTree, ← TensorWord.map_eq_compare id (α_ A B D).hom h]
  simp only [fMove, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rfl

variable [BraidedCategory C]

/-- Exchange two subtrees by the positive crossing `β(⟦A⟧,⟦B⟧)`. -/
def exchange (A B : Tree) (T : C) :
    (space k (A ⊗ B) T) ≃ₗ[k] (space k (B ⊗ A) T) :=
  realize k (A ⊗ B) T ≪≫ₗ rMove k (obj A) (obj B) T ≪≫ₗ (realize k (B ⊗ A) T).symm

/-- On a labelled fork, exchange swaps the child states and acts on the
vertex by `R : Hom(T,i ⊗ j) → Hom(T,j ⊗ i)`. -/
theorem exchange_join (A B : Tree) (T : C) (i j : SimpleClass C)
    (x : space k A i.rep) (y : space k B j.rep) (f : T ⟶ i.rep ⊗ j.rep) :
    exchange k A B T (join k A B T i j x y f) =
      join k B A T j i y x (rMove k i.rep j.rep T f) := by
  apply (realize k (B ⊗ A) T).injective
  refine ((realize k (B ⊗ A) T).apply_symm_apply
    (rMove k (obj A) (obj B) T (realize k (.tensor A B) T (join k A B T i j x y f)))).trans ?_
  refine (congrArg (rMove k (obj A) (obj B) T) (realize_join k A B T i j x y f)).trans ?_
  refine Eq.trans ?_ (realize_join k B A T j i y x (rMove k i.rep j.rep T f)).symm
  rw [rMove_apply, rMove_apply, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality]

end CatLib.ModularFunctor.FusionTree
