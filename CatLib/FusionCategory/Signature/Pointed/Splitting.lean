/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:41:34 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.OddCharge
public import CatLib.FusionCategory.Grading.HallExistence
public import CatLib.FusionCategory.SuperWitt.PointedComplement
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # Splitting pointed Witt classes into factors of coprime orders -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false


open ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory

def Presents (x : WittGroup ℂ) (n : ℕ) : Prop :=
  ∃ X : Model ℂ, classOf X = x ∧ IsPointedTensorCategory (C:=X.C) ∧
    fusionGlobalFPDim (C:=X.C) ℂ = n

variable {x y : WittGroup ℂ} {m n : ℕ}

theorem product_pointed {X Y U : Model ℂ} (t : Product X Y U)
    (p : IsPointedTensorCategory (C:=X.C)) (q : IsPointedTensorCategory (C:=Y.C)) :
    IsPointedTensorCategory (C:=U.C) := by
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ U.C
  apply (pointed_iff_globalFPDim_eq_rank ℂ).mpr
  rw [← t.globalFPDim,(pointed_iff_globalFPDim_eq_rank ℂ).mp p,
    (pointed_iff_globalFPDim_eq_rank ℂ).mp q,← Fintype.card_congr t.simplePairs.1,
    Fintype.card_prod,Nat.cast_mul]

theorem pointed_one {V : Model ℂ} (d : fusionGlobalFPDim (C:=V.C) ℂ = 1) :
    IsPointedTensorCategory (C:=V.C) := by
  let := SimpleClass.fintype ℂ V.C
  let : Nonempty (SimpleClass V.C) := ⟨fusionUnitClass ℂ⟩
  apply (pointed_iff_globalFPDim_eq_rank ℂ).mpr
  exact le_antisymm (by rw [d]; exact_mod_cast (Fintype.card_pos (α:=SimpleClass V.C))) (rank_le_globalFPDim ℂ)

theorem Presents.add (a : Presents x m) (b : Presents y n) : Presents (x+y) (m*n) := by
  obtain ⟨X,rfl,p,d⟩ := a
  obtain ⟨Y,rfl,q,e⟩ := b
  let U := X.tensor Y
  let t := X.tensorProduct Y
  refine ⟨U,t.add.symm,?_,by rw [← t.globalFPDim,d,e,Nat.cast_mul]⟩
  exact product_pointed t p q

theorem Presents.neg (a : Presents x m) : Presents (-x) m := by
  obtain ⟨X,rfl,p,d⟩ := a
  exact ⟨X.reverse,reverse_class X,p,d⟩

theorem presents_zero : Presents 0 1 := by
  suffices ∀ V : Model ℂ, classOf V = 0 → fusionGlobalFPDim (C:=V.C) ℂ = 1 → Presents 0 1 from
    this (vec ℂ) vec_zero (FiniteVectorSpaces.fusionGlobalFPDim_eq_one ℂ)
  intro V e d
  exact ⟨V,e,pointed_one (V:=V) d,by rw [d,Nat.cast_one]⟩

theorem presents_iff : x ∈ pointedSubgroup ℂ ↔ ∃ n, Presents x n := by
  constructor
  · intro a
    induction a using AddSubgroup.closure_induction with
    | mem u h =>
      obtain ⟨X,p,rfl⟩ := h
      let := SimpleClass.fintype ℂ X.C
      exact ⟨_,X,rfl,p,(pointed_iff_globalFPDim_eq_rank ℂ).mp p⟩
    | zero => exact ⟨_,presents_zero⟩
    | add _ _ _ _ a b =>
      obtain ⟨_,h⟩ := a
      obtain ⟨_,t⟩ := b
      exact ⟨_,h.add t⟩
    | neg _ _ a =>
      obtain ⟨_,h⟩ := a
      exact ⟨_,h.neg⟩
  rintro ⟨n,X,rfl,p,_⟩
  exact pointed_mem (X:=X) p

theorem Presents.pos (a : Presents x m) : 0 < m := by
  obtain ⟨X,_,p,d⟩ := a
  let := SimpleClass.fintype ℂ X.C
  let : Nonempty (SimpleClass X.C) := ⟨fusionUnitClass ℂ⟩
  rw [(pointed_iff_globalFPDim_eq_rank ℂ).mp p] at d
  rw [← Nat.cast_injective (R:=ℝ) d]
  exact Fintype.card_pos

/-- Keep the two braided embeddings, so that invariants of objects in
either Hall factor can be compared with those in the original category. -/
theorem split_product {X : Model ℂ} (p : IsPointedTensorCategory (C := X.C))
    (d : fusionGlobalFPDim (C := X.C) ℂ = ((m*n : ℕ) : ℝ)) (cop : m.Coprime n) :
    ∃ Y Z : Model ℂ, Nonempty (Product Y Z X) ∧
      IsPointedTensorCategory (C := Y.C) ∧ IsPointedTensorCategory (C := Z.C) ∧
      fusionGlobalFPDim (C := Y.C) ℂ = m ∧ fusionGlobalFPDim (C := Z.C) ℂ = n := by
  let := SimpleClass.fintype ℂ X.C
  have nil := nilpotent_of_pointed ℂ p
  have tot : (⊤ : ClosedSimpleClasses ℂ X.C).natOrder = m*n :=
    Nat.cast_injective (R:=ℝ) (by rw [natOrder_cast nil,fpDim_top,d])
  obtain ⟨S,_,s⟩ := hall_existence.{1,0,0} nil m n cop tot
  have t : S.centralizer.natOrder = n := by
    apply Nat.eq_of_mul_eq_mul_left (natOrder_pos nil S)
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,natOrder_cast nil,natOrder_cast nil,
      S.fpDim_mul_centralizer_of_ambient_nondegenerate X.nd,d,Nat.cast_mul,← natOrder_cast nil S,s]
  have nd : IsMugerNondegenerate S.Category :=
    S.nondegenerate_iff_inf_centralizer.mpr (inf_of_coprime nil _ _ (by rw [s,t]; exact cop))
  let Y := ofCategory ℂ S.Category nd
  let Z := ofCategory ℂ S.centralizer.Category ((S.nondegenerate_centralizer_iff nd).mpr X.nd)
  let prod : Product Y Z X := {
    F := S.property.ι
    G := S.centralizer.property.ι
    ff := S.property.fullyFaithfulι
    gg := S.centralizer.property.fullyFaithfulι
    centralizer := by
      intro W
      have eq : S.centralizer.property W ↔ ∀ V : S.Category, Centralizes V.obj W := by
        rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
        exact ⟨fun h V => (h V.obj V.property).symm,fun h V hv => (h ⟨V,hv⟩).symm⟩
      change S.centralizer.property.ι.essImage W ↔ ∀ V : S.Category, Centralizes V.obj W
      rw [← eq]
      exact ⟨fun ⟨V,⟨e⟩⟩ => S.centralizer.property.prop_of_iso e V.property,
        fun h => ⟨⟨W,h⟩,⟨Iso.refl _⟩⟩⟩ }
  refine ⟨Y,Z,⟨prod⟩,SuperCenter.pointed_subcategory p S,
    SuperCenter.pointed_subcategory p S.centralizer,?_,?_⟩
  · exact (natOrder_cast nil S).symm.trans (congrArg Nat.cast s)
  · exact (natOrder_cast nil S.centralizer).symm.trans (congrArg Nat.cast t)

theorem Presents.split (a : Presents x (m*n)) (cop : m.Coprime n) :
    ∃ y z, Presents y m ∧ Presents z n ∧ x = y+z := by
  obtain ⟨X,rfl,p,d⟩ := a
  obtain ⟨Y,Z,⟨prod⟩,q,r,e,f⟩ := split_product (X:=X) p d cop
  exact ⟨_,_,⟨Y,rfl,q,e⟩,⟨Z,rfl,r,f⟩,prod.add.symm⟩

end CatLib.Signature.Pointed
