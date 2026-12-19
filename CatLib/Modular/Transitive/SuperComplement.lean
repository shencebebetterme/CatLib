/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:29:46 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperInequivalence

/-! # Complementary ribbon factors over the transparent subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
/-- Internal relative product inside A. Both factors use the ambient
ribbon and their respective centers coincide with the ambient center. -/
structure Complementary (r : RibbonStructure C) (A P Q : Sub) : Prop where
  base_left : Z ≤ P
  base_right : Z ≤ Q
  left : SuperAction (P.restrictRibbon r)
  right : SuperAction (Q.restrictRibbon r)
  join : P ⊔ Q = A
  meet : P ⊓ Q = Z
  complement : A ⊓ P.centralizer = Q
  reverse : A ⊓ Q.centralizer = P
  dimension : P.fpDim * Q.fpDim = A.fpDim * 2
  twist : ∀ (X : P.Category) (Y : Q.Category), r.θ.hom.app (X.obj ⊗ Y.obj) =
    P.property.ι.map ((P.restrictRibbon r).θ.hom.app X) ⊗ₘ
    Q.property.ι.map ((Q.restrictRibbon r).θ.hom.app Y)

theorem SuperAction.relative (h : SuperAction r) {A P Q : Sub}
    (p : Z ≤ P) (q : Z ≤ Q) (gen : P ⊔ Q = A) (comm : Q ≤ P.centralizer) :
    Complementary r A P Q := by
  have meet : P ⊓ Q = Z := le_antisymm
    ((inf_le_inf_left P comm).trans (h.center_le P)) (le_inf p q)
  refine ⟨p,q,h.sub_super p,h.sub_super q,gen,meet,?_,?_,?_,?_⟩
  · rw [← gen,inf_comm,sup_comm,inf_sup_of_le Q P _ comm,inf_comm P.centralizer]
    exact sup_eq_left.mpr ((h.center_le P).trans q)
  · rw [← gen,inf_comm,inf_sup_of_le P Q _ ((le_centralizer_iff ..).mp comm),inf_comm Q.centralizer]
    exact sup_eq_left.mpr ((h.center_le Q).trans p)
  · have dim : ClosedSimpleClasses.fpDim (Z) = 2 := by
      let s := h.slight.some
      let := SimpleClass.fintype ℂ (SVec ℂ)
      have eq : Z = FusionImage.classes ℂ s.F s.ff := by
        apply SetLike.ext
        intro i
        change braidedCentralizer (⊤ : Sub).property i.rep ↔ s.F.essImage i.rep
        rw [s.transparent,property_top]
        exact ⟨fun b Y => b Y trivial,fun b Y _ => b Y⟩
      rw [eq,FusionImage.fpDim,SVec.globalFPDim]
    rw [fpDim_mul_eq_sup_mul_inf,gen,meet,dim]
  intro X Y
  have c := (property_le_iff ..).mpr comm _ Y.property
  rw [centralizer,centralizerClasses_property] at c
  rw [r.tensor,(c X.obj X.property).symm,Category.id_comp]
  rfl

theorem SuperAction.complement (h : SuperAction r) {A P : Sub} (p : Z ≤ P) (le : P ≤ A) :
    Complementary r A P (A ⊓ P.centralizer) :=
  h.relative p (le_inf (p.trans le) (centralizer_antitone le_top)) (h.split le).symm inf_le_right
end CatLib.Transitive
