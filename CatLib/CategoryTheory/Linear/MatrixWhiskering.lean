/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:31:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixTensor

/-! # Entries of composites in the monoidal additive envelope

Whiskering only sums over the changing index. The associator and
unitors transport entries along the corresponding bijections.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Category Limits MonoidalCategory MonoidalPreadditive Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {M N P Q : Mat_ C}

theorem entry_whiskerRight (g : Q ⟶ M ⊗ P) (f : M ⟶ N) (a : Q.ι) (j : N.ι) (k : P.ι) :
    (g ≫ f ▷ P) a (j,k) = ∑ i, g a (i,k) ≫ f i j ▷ P.X k := by
  change ∑ z : M.ι × P.ι, g a z ≫ (f z.1 j ⊗ₘ (𝟙 P) z.2 k) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single k,Mat_.id_apply_self,tensorHom_id]
  exact fun l h => by rw [Mat_.id_apply_of_ne _ _ _ h,tensor_zero,comp_zero]

theorem entry_whiskerLeft (g : Q ⟶ P ⊗ M) (f : M ⟶ N) (a : Q.ι) (k : P.ι) (j : N.ι) :
    (g ≫ P ◁ f) a (k,j) = ∑ i, g a (k,i) ≫ P.X k ◁ f i j := by
  change ∑ z : P.ι × M.ι, g a z ≫ ((𝟙 P) z.1 k ⊗ₘ f z.2 j) = _
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single k,Mat_.id_apply_self,id_tensorHom]
  exact fun l h => by rw [Mat_.id_apply_of_ne _ _ _ h,zero_tensor,comp_zero]

omit [MonoidalPreadditive C]

theorem entry_associator (g : Q ⟶ (M ⊗ N) ⊗ P) (a : Q.ι) (i : M.ι) (j : N.ι) (k : P.ι) :
    (g ≫ (α_ M N P).hom) a (i,j,k) = g a ((i,j),k) ≫ (α_ (M.X i) (N.X j) (P.X k)).hom := by
  rw [associator_hom]
  exact comp_reindexMap_apply g _ _ a ((i,j),k)

theorem entry_associator_inv (g : Q ⟶ M ⊗ N ⊗ P) (a : Q.ι) (i : M.ι) (j : N.ι) (k : P.ι) :
    (g ≫ (α_ M N P).inv) a ((i,j),k) = g a (i,j,k) ≫ (α_ (M.X i) (N.X j) (P.X k)).inv := by
  apply (cancel_mono (α_ (M.X i) (N.X j) (P.X k)).hom).mp
  rw [← entry_associator,assoc,Iso.inv_hom_id,comp_id,assoc,Iso.inv_hom_id,comp_id]

theorem entry_leftUnitor (g : Q ⟶ 𝟙_ (Mat_ C) ⊗ M) (a : Q.ι) (i : M.ι) :
    (g ≫ (λ_ M).hom) a i = g a (PUnit.unit,i) ≫ (λ_ (M.X i)).hom := by
  rw [leftUnitor_hom]
  exact comp_reindexMap_apply g _ _ a (PUnit.unit,i)

theorem entry_rightUnitor (g : Q ⟶ M ⊗ 𝟙_ (Mat_ C)) (a : Q.ι) (i : M.ι) :
    (g ≫ (ρ_ M).hom) a i = g a (i,PUnit.unit) ≫ (ρ_ (M.X i)).hom := by
  rw [rightUnitor_hom]
  exact comp_reindexMap_apply g _ _ a (i,PUnit.unit)

theorem entry_rightUnitor_inv (M : Mat_ C) (a i : M.ι) :
    (ρ_ M).inv a (i,PUnit.unit) = (𝟙 M) a i ≫ (ρ_ (M.X i)).inv := by
  apply (cancel_mono (ρ_ (M.X i)).hom).mp
  rw [← entry_rightUnitor,Iso.inv_hom_id,assoc,Iso.inv_hom_id,comp_id]

end CatLib.AdditiveEnvelope
