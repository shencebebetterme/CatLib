import CatLib.TQFT.TreeBlocks
import CatLib.TQFT.TreeMoves

/-! Tree coordinates on a four-point sphere and after cutting two handles. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
open CatLib.ModularFunctor.FusionTree
open scoped DirectSum Classical
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]

local notation "leaf" => FreeMonoidalCategory.of

example (H X Y Z T : C) :
    (space k ((leaf X ⊗ leaf Y) ⊗ (leaf Z ⊗ leaf T)) (𝟙_ C)) ≃ₗ[k]
      surfaceBlock H 0 [X, Y, Z, T] :=
  sphereEquiv k H _ _ rfl

example (T : C) (A B D : FreeMonoidalCategory C)
    (l : TensorWord.leaves A = TensorWord.leaves B)
    (r : TensorWord.leaves B = TensorWord.leaves D) :
    changeTree k T l ≪≫ₗ changeTree k T r ≪≫ₗ changeTree k T (l.trans r).symm =
      LinearEquiv.refl k _ := by
  rw [changeTree_trans, changeTree_trans, changeTree_refl]

variable [BraidedCategory C] [Fintype (SimpleClass C)]

example (L : List C) :
    (⨁ I : Fin 2 → SimpleClass C,
      (space k (TensorWord.bracket (L ++ handleLabels I)) (𝟙_ C) : Type _)) ≃ₗ[k]
      block k C 2 L :=
  standardSurfaceEquiv k 2 L

#print axioms contract_vertex
#print axioms realize
#print axioms realize_join
#print axioms changeTree_refl
#print axioms changeTree_trans
#print axioms changeTree_fMove
#print axioms exchange_join
#print axioms changeTree_sphereEquiv
#print axioms surfaceEquiv
#print axioms standardSurfaceEquiv
