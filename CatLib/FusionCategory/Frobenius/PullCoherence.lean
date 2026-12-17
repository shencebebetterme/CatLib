/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:48:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullOperations

/-! # Coherence in the transported word norms -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame
variable (F : D ⥤ C) [F.Monoidal] {X Y Z U : D}
    (x : SumFrame L (F.obj X)) (y : SumFrame L (F.obj Y))
    (z : SumFrame L (F.obj Z)) (t : SumFrame L (F.obj U))
    {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

variable (h : WordLattice p δ ar w a) (c : Associators L a w)
    (b : Unitors u e a w)

include c in
theorem mapped_assoc :
    Small F (product F (product F x y) z) (product F x (product F y z)) h (α_ X Y Z).hom := by
  unfold Small product
  rw [along_left,along_right,along_trans,along_trans,norm_along]
  simp only [Iso.trans_hom,Iso.trans_inv,tensorIso_hom,tensorIso_inv,Iso.refl_hom,Iso.refl_inv,
    μIso_hom,μIso_inv,MonoidalCategory.tensorHom_id,id_tensorHom,Category.assoc,
    ← map_associator']
  exact assoc_hom x y z h c

include c in
theorem mapped_assoc_inv :
    Small F (product F x (product F y z)) (product F (product F x y) z) h (α_ X Y Z).inv := by
  unfold Small product
  rw [along_right,along_left,along_trans,along_trans,norm_along]
  simp only [Iso.trans_hom,Iso.trans_inv,tensorIso_hom,tensorIso_inv,Iso.refl_hom,Iso.refl_inv,
    μIso_hom,μIso_inv,MonoidalCategory.tensorHom_id,id_tensorHom,Category.assoc,
    ← map_associator_inv']
  exact assoc_inv x y z h c

include b

theorem mapped_left_unit : Small F (product F (neutral F e) x) x h (λ_ X).hom := by
  rw [Small,neutral,product,along_left,along_trans,norm_first,Iso.trans_hom,
    tensorIso_hom,Iso.refl_hom,MonoidalCategory.tensorHom_id,εIso_hom,μIso_hom,
    Category.assoc,← Functor.LaxMonoidal.left_unitality]
  exact left_hom x h b

theorem mapped_left_inv : Small F x (product F (neutral F e) x) h (λ_ X).inv := by
  rw [Small,neutral,product,along_left,along_trans,norm_second,Iso.trans_inv,
    tensorIso_inv,Iso.refl_inv,MonoidalCategory.tensorHom_id,εIso_inv,μIso_inv,
    ← Functor.OplaxMonoidal.left_unitality]
  exact left_inv x h b

theorem mapped_right_unit : Small F (product F x (neutral F e)) x h (ρ_ X).hom := by
  rw [Small,neutral,product,along_right,along_trans,norm_first,Iso.trans_hom,
    tensorIso_hom,Iso.refl_hom,id_tensorHom,εIso_hom,μIso_hom,
    Category.assoc,← Functor.LaxMonoidal.right_unitality]
  exact right_hom x h b

theorem mapped_right_inv : Small F x (product F x (neutral F e)) h (ρ_ X).inv := by
  rw [Small,neutral,product,along_right,along_trans,norm_second,Iso.trans_inv,
    tensorIso_inv,Iso.refl_inv,id_tensorHom,εIso_inv,μIso_inv,
    ← Functor.OplaxMonoidal.right_unitality]
  exact right_inv x h b

end SumFrame
end CatLib.Frobenius.FusionTree
