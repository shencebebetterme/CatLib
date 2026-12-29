/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:21:49 +08:00
-/
/-
The associativity proof adapts Mathlib.CategoryTheory.Monoidal.Braided.Basic.
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import CatLib.CategoryTheory.Monoidal.CentralInterchange
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.FusionCategory.Deligne.FactorProduct
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Tensor factorization from an interchange of subcategories

A coherent exchange between two factors is enough to make ordered
multiplication a tensor equivalence. The ambient category need not carry
a braiding, and no crossings within either factor are used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

namespace CentralHopf
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Reorder three pairs. The two exchanges on disjoint pairs commute. -/
theorem cross_assoc {b c d e : C} (a f : C) (u : b ⊗ c ≅ c ⊗ b) (v : d ⊗ e ≅ e ⊗ d)
    (w : b ⊗ e ≅ e ⊗ b) :
    cross a u.hom d ▷ (e ⊗ f) ≫ cross (a ⊗ c) (crossProduct w v).hom f ≫
      ((α_ a c e).hom ⊗ₘ (α_ b d f).hom) =
    (α_ (a ⊗ b) (c ⊗ d) (e ⊗ f)).hom ≫ (a ⊗ b) ◁ cross c v.hom f ≫
      cross a (crossTests u w).hom (d ⊗ f) := by
  unfold cross
  simp only [crossProduct,crossTests,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (u.hom ▷ (d ⊗ e) ≫ (c ⊗ b) ◁ v.hom) ▷ f ⊗≫
        a ◁ c ◁ w.hom ▷ d ▷ f ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end CentralHopf

namespace ClosedSimpleClasses
open DeligneTensorProduct ExactFactorization
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- A lift of the second factor to the relative center of the first,
using the given inclusion on objects and morphisms. -/
structure FactorInterchange (S T : ClosedSimpleClasses k C) where
  move (X : T.Category) : RelativeHalfBraiding S.property.ι X.obj
  naturality {X Y : T.Category} (f : X ⟶ Y) (Z : S.Category) :
    f.hom ▷ Z.obj ≫ ((move Y).β Z).hom = ((move X).β Z).hom ≫ Z.obj ◁ f.hom
  tensor (X Y : T.Category) (Z : S.Category) :
    (move (X ⊗ Y)).β Z = ((move X).tensor (move Y)).β Z

namespace FactorInterchange
variable (s : S.FactorInterchange T)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem move_tensor (X : T.Category) (Y Z : S.Category) :
    (s.move X).β (Y ⊗ Z) = crossTests ((s.move X).β Y) ((s.move X).β Z) := by
  apply Iso.ext
  have h := (s.move X).monoidal Y Z
  change X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 (Y.obj ⊗ Z.obj) ▷ X.obj at h
  simpa [crossTests] using h

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem swap_natural {X Y : T.Category} {U V : S.Category} (f : X ⟶ Y) (g : U ⟶ V) :
    (f.hom ⊗ₘ g.hom) ≫ ((s.move Y).β V).hom =
      ((s.move X).β U).hom ≫ (g.hom ⊗ₘ f.hom) := by
  rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def',assoc]
  have h : Y.obj ◁ g.hom ≫ ((s.move Y).β V).hom = ((s.move Y).β U).hom ≫ g.hom ▷ Y.obj :=
    (s.move Y).naturality g
  rw [h,← assoc,s.naturality,assoc]
  rfl

/-- The associators around the exchange of the middle two factors. -/
def comparison (x y : S.Category × T.Category) :
    (ordered S T).obj.obj x ⊗ (ordered S T).obj.obj y ≅ (ordered S T).obj.obj (x ⊗ y) :=
  let a := x.1.obj
  let b := x.2.obj
  let c := y.1.obj
  let d := y.2.obj
  α_ a b (c ⊗ d) ≪≫ whiskerLeftIso a (α_ b c d).symm ≪≫
    whiskerLeftIso a (whiskerRightIso ((s.move x.2).β y.1) d) ≪≫
    whiskerLeftIso a (α_ c b d) ≪≫ (α_ a c (b ⊗ d)).symm

@[instance_reducible] def monoidal : (ordered S T).obj.Monoidal := by
  refine (coreMonoidalOfAssociativity (ordered S T).obj (λ_ (𝟙_ C)).symm s.comparison ?_ ?_).toMonoidal
  · intro x y z w f g
    exact CentralHopf.cross_nat f.1.hom f.2.hom g.1.hom g.2.hom (s.swap_natural f.2 g.1)
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    change CentralHopf.cross a.obj ((s.move b).β c).hom d.obj ▷ (e.obj ⊗ f.obj) ≫
      CentralHopf.cross (a.obj ⊗ c.obj) ((s.move (b ⊗ d)).β e).hom f.obj ≫
      ((α_ a.obj c.obj e.obj).hom ⊗ₘ (α_ b.obj d.obj f.obj).hom) =
      (α_ (a.obj ⊗ b.obj) (c.obj ⊗ d.obj) (e.obj ⊗ f.obj)).hom ≫
        (a.obj ⊗ b.obj) ◁ CentralHopf.cross c.obj ((s.move d).β e).hom f.obj ≫
        CentralHopf.cross a.obj ((s.move b).β (c ⊗ e)).hom (d.obj ⊗ f.obj)
    rw [s.tensor,s.move_tensor]
    exact CentralHopf.cross_assoc _ _ _ _ ((s.move b).β e)

include s in
/-- The ordered multiplication equivalence with its tensor comparison. -/
theorem tensor_equivalence (h : S.ExactFactorization T) :
    TensorCategory.IsTensorEquivalent k (FusionProduct k S.Category T.Category) C := by
  let L := ofFusion k S.Category T.Category
  let H := ordered S T
  let := h.ordered_equivalence L
  let := s.monoidal
  exact (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨(L.lift H).obj.asEquivalence,DeligneTensorProduct.monoidalLift H,
      rightExactFunctor_le_additiveFunctor _ _ _ (L.lift H).property.1,
      (L.lift H).property.2⟩

end FactorInterchange
end ClosedSimpleClasses
end CatLib
