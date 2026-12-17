/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:31:12 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessDimension
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Uniqueness of a quasi-fiber functor up to twist (EGNO 5.12.8)

First choose the natural isomorphism of the underlying functors to preserve
the chosen unit identifications. Pull the second comparison back along this
isomorphism and use the twist of Definition 5.12.2 on the original functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiFiberStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Scalar
variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- A change of scale on the unit gives a natural change of scale on all objects. -/
def changeScale (u : 𝟙_ D ≅ 𝟙_ D) : 𝟭 D ≅ 𝟭 D :=
  (leftUnitorNatIso D).symm ≪≫ (tensoringLeft D).mapIso u ≪≫ leftUnitorNatIso D

theorem changeScale_unit (u : 𝟙_ D ≅ 𝟙_ D) :
    (changeScale u).hom.app (𝟙_ D) = u.hom := by
  change (λ_ (𝟙_ D)).inv ≫ u.hom ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom = _
  apply (cancel_epi (λ_ (𝟙_ D)).hom).mp
  rw [Iso.hom_inv_id_assoc, unitors_equal, rightUnitor_naturality]

end Scalar

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F G : C ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)

/-- Rescale a natural isomorphism to match the two specified unit maps. -/
def matchUnit (e : F ≅ G) : F ≅ G :=
  let u := K.unitIso ≪≫ (e.app (𝟙_ C)).symm ≪≫ J.unitIso.symm
  NatIso.ofComponents (fun X => (changeScale u).app (F.obj X))
    (fun f => (changeScale u).hom.naturality (F.map f)) ≪≫ e

theorem matchUnit_unit (e : F ≅ G) :
    J.unitIso.hom ≫ (J.matchUnit K e).hom.app (𝟙_ C) = K.unitIso.hom := by
  let u := K.unitIso ≪≫ (e.app (𝟙_ C)).symm ≪≫ J.unitIso.symm
  change J.unitIso.hom ≫ (changeScale u).hom.app (F.obj (𝟙_ C)) ≫ e.hom.app (𝟙_ C) = _
  have hn : J.unitIso.hom ≫ (changeScale u).hom.app (F.obj (𝟙_ C)) =
      (changeScale u).hom.app (𝟙_ (ModuleCat k)) ≫ J.unitIso.hom :=
    (changeScale u).hom.naturality J.unitIso.hom
  rw [← Category.assoc, hn, changeScale_unit]
  simp [u]

/-- Pull the quasi-tensor structure of G back along a natural isomorphism.
The exact linear functor data are retained from F. -/
def pullback (e : F ≅ G) : QuasiFiberStructure k F where
  base := J.base
  unitIso := K.unitIso ≪≫ (e.app (𝟙_ C)).symm
  tensorIso := Functor.isoWhiskerRight (NatIso.prod e e) (tensor (ModuleCat k)) ≪≫
    K.tensorIso ≪≫ (Functor.isoWhiskerLeft (tensor C) e).symm

/-- On different underlying functors, first identify the two functors via e.
The twist is then precisely the natural automorphism of Definition 5.12.2. -/
def comparisonTwist (e : F ≅ G) :
    F.prod F ⋙ tensor (ModuleCat k) ≅ F.prod F ⋙ tensor (ModuleCat k) :=
  J.twist (J.pullback K e)

/-- The component form of the comparison after applying the twist. -/
theorem comparisonTwist_tensor (e : F ≅ G) (X Y : C) :
    (J.comparisonTwist K e).hom.app (X, Y) ≫ J.tensorIso.hom.app (X, Y) ≫
      e.hom.app (X ⊗ Y) =
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) := by
  have ht := NatTrans.congr_app (J.twist_comp (J.pullback K e)) (X, Y)
  rw [← Category.assoc]
  refine (congrArg (fun f => f ≫ e.hom.app (X ⊗ Y)) ht).trans ?_
  change ((e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) ≫ e.inv.app (X ⊗ Y)) ≫
    e.hom.app (X ⊗ Y) = _
  simp

variable [MonoidalPreadditive C] [RingCategory k C] [RightRigidCategory C]
  [FiniteAbelianCategory k C]

/-- EGNO 5.12.8. The natural isomorphism preserves the specified unit maps
and intertwines the tensor comparisons after twisting the first one.
Only the left duals of EGNO (Mathlib right duals) are required. -/
theorem unique_up_to_twist :
    ∃ (e : F ≅ G) (β : F.prod F ⋙ tensor (ModuleCat k) ≅ F.prod F ⋙ tensor (ModuleCat k)),
      J.unitIso.hom ≫ e.hom.app (𝟙_ C) = K.unitIso.hom ∧
      ∀ X Y : C, β.hom.app (X, Y) ≫ J.tensorIso.hom.app (X, Y) ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) := by
  obtain ⟨i⟩ := J.nonempty_iso K
  let e := J.matchUnit K i
  exact ⟨e, J.comparisonTwist K e, J.matchUnit_unit K i, J.comparisonTwist_tensor K e⟩

end CatLib.QuasiFiberStructure
