/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:03:34 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Fiber
public import CatLib.FusionCategory.Dimension.IntegralSubcategory

/-! # Support, integrality and labels in a fiber square -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open Frobenius FusionCenter
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [Fintype (SimpleClass (FusionProduct k C C))] (γ : FusionGrading k C G)
local notation "Q" => FusionProduct k C C
local notation "S" => diagonalClasses (productGrading γ γ)
local notation "T" => ofFusion k C C
set_option quotPrecheck false
local notation "J" => (ofFusion k C C).tensor.obj

theorem product_support {g : G} {X Y : C}
    (x : γ.component k C g X) (y : γ.component k C g Y) :
    (productGrading γ γ).component k Q (g,g) ((J).obj (X,Y)) := by
  intro i hi
  obtain ⟨⟨l,m⟩,rfl⟩ := (pairClasses k C C).surjective i
  rw [productGrading_degree]
  obtain ⟨f,hf⟩ := hi
  let e := exteriorRep k l m
  have nz : e.inv ≫ f ≠ 0 := fun h => hf ((cancel_epi e.inv).mp (by simpa using h))
  have p : 0 < Module.finrank k ((J).obj (l.rep,m.rep) ⟶ (J).obj (X,Y)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nz⟩
  rw [← ((T).exteriorHomEquiv l.rep X m.rep Y).finrank_eq,Module.finrank_tensorProduct] at p
  have hl := Nat.pos_of_ne_zero (left_ne_zero_of_mul p.ne')
  have hm := Nat.pos_of_ne_zero (right_ne_zero_of_mul p.ne')
  exact Prod.ext (x l (Module.finrank_pos_iff_exists_ne_zero.mp hl))
    (y m (Module.finrank_pos_iff_exists_ne_zero.mp hm))

theorem product_diagonal {g : G} {X Y : C}
    (x : γ.component k C g X) (y : γ.component k C g Y) :
    (S).property ((J).obj (X,Y)) := by
  intro i hi
  have h := product_support γ x y i hi
  change ((productGrading γ γ).degree i).1 = ((productGrading γ γ).degree i).2
  rw [h]

theorem square_integral (int : IsIntegralFusion (C := C) k) :
    IsIntegralFusion (C := fiberSquare γ) k := by
  intro X
  rw [(S).fpDim_obj]
  rw [← integralClasses_iff k]
  intro i _
  obtain ⟨⟨l,m⟩,rfl⟩ := (pairClasses k C C).surjective i
  obtain ⟨a,ha⟩ := int l.rep
  obtain ⟨b,hb⟩ := int m.rep
  exact ⟨a*b,by rw [fusionFPDim_iso k (exteriorRep k l m),fusionProduct_objFPDim,
    ha,hb,Int.cast_mul]⟩

variable [Fintype (SimpleClass (fiberSquare γ))]

abbrev squareGrading := diagonalGrading (productGrading γ γ)

theorem square_label (i : SimpleClass (fiberSquare γ)) :
    ∃ l m : SimpleClass C, γ.degree l = (squareGrading γ).degree i ∧
      γ.degree m = (squareGrading γ).degree i ∧
      Nonempty (i.rep.obj ≅ (J).obj (l.rep,m.rep)) := by
  let r := ((S).simpleEquiv i).val
  obtain ⟨⟨l,m⟩,eq⟩ := (pairClasses k C C).surjective r
  have e := (S).underlyingRepIso i
  change r.rep ≅ i.rep.obj at e
  have d : (productGrading γ γ).degree r = (γ.degree l,γ.degree m) := by
    rw [←eq,productGrading_degree]
  have h : ((productGrading γ γ).degree r).1 = ((productGrading γ γ).degree r).2 :=
    ((S).simpleEquiv i).property
  exact ⟨l,m,(congrArg Prod.fst d).symm,(congrArg Prod.snd d).symm.trans h.symm,
    ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.rep eq.symm) ≪≫ exteriorRep k l m⟩⟩

end CatLib.DiagonalBraid
