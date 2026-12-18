/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:21:29 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CrossedBlocks
public import CatLib.FusionCategory.Pointed.Rank

/-! # Property F for centers of integral crossed extensions with pointed neutral component -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open DiagonalBraid Limits ArtinBraid
set_option maxHeartbeats 550000
local notation "D" => γ.Component 1
variable [Fintype G]

include B in
theorem exists_full_neutral {A : Type u} [Finite A] (e : A ≃ SimpleClass (γ.Component 1)) :
    ∃ (Y : EquivariantObject G C) (hy : γ.component k C 1 Y.obj),
      ∀ i : SimpleClass (γ.Component 1), ∃ f : i.rep ⟶ (⟨Y.obj,hy⟩ : γ.Component 1), f ≠ 0 := by
  let := Fintype.ofFinite A
  let X : γ.Component 1 := ⨁ fun i => (e i).rep
  refine ⟨(induction G C).obj X.obj,B.induction_neutral X.property,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  let f : (e j).rep ⟶ X := biproduct.ι (fun i => (e i).rep) j
  let r : X ⟶ (e j).rep := biproduct.π (fun i => (e i).rep) j
  have fr : f ≫ r = 𝟙 _ := biproduct.ι_π_self _ _
  refine ⟨(γ.component k C 1).homMk (f.hom ≫ inductionι G X.obj),fun h => ?_⟩
  have z : f.hom ≫ inductionι G X.obj = 0 := congrArg (fun u => u.hom) h
  have zf : f.hom = 0 := by
    simpa using congrArg (fun u => u ≫ inductionπ G X.obj) z
  exact id_nonzero _ (fr.symm.trans (by rw [show f = 0 from
    (γ.component k C 1).hom_ext zf,zero_comp]))

/-- The eight-copy criterion applies to an integral crossed extension
of a pointed nondegenerate braided fusion category. -/
theorem center_propertyF [CharZero k] (int : IsIntegralFusion (C := C) k)
    (pt : IsPointedTensorCategory (C := γ.Component 1))
    (nd : letI := B.neutralBraided; IsMugerNondegenerate (γ.Component 1)) :
    PropertyF (Center C) := by
  let := B.neutralBraided
  let := B.neutralBraidedFusion
  let : CommGroup (Skeleton (D))ˣ := inferInstance
  let := SimpleClass.fintype k (D)
  let := FusionCategory.simpleUnit (C := D) k
  let : Finite (Skeleton (D))ˣ := Finite.of_equiv _ (simpleClassEquivTensorUnits pt)
  let A := Shrink.{u} (Skeleton (D))ˣ
  let uA : A ≃* (Skeleton (D))ˣ := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
  let : Finite A := Finite.of_equiv _ uA.symm.toEquiv
  let L := pointedLabels (k := k) (A := A) pt nd uA
  obtain ⟨Y,hy,full⟩ := B.exists_full_neutral L.e
  obtain ⟨P⟩ := B.crossed_blocks Y hy full L
  apply P.center_propertyF int
  rw [← γ.globalFPDim_neutral_eq,(pointed_iff_globalFPDim_eq_rank k).mp pt,
    Nat.card_prod,Nat.card_congr L.e,Nat.card_eq_fintype_card,Nat.cast_mul,sq]

end CatLib.CrossedBraiding
