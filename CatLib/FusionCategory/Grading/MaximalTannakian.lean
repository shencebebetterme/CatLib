/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:48:07 +08:00
-/
module

public import CatLib.FusionCategory.Grading.IntegralCore
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # Choosing a Tannakian subcategory of largest dimension -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} {C : Type (u+1)} [Field k] [IsAlgClosed k] [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
attribute [local instance] finiteSub
variable [CharZero k]
set_option maxHeartbeats 720000

def TannakianBound (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1))
    [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (n : ℕ) : Prop := ∀ T : ClosedSimpleClasses k C, T.Tannakian → T.fpDim ≤ n

theorem exists_maximal_representation :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (_ : LinearBraidedEmbedding k (FDRep k G) C),
      TannakianBound k C (Fintype.card G) := by
  let := Fintype.ofFinite (ClosedSimpleClasses k C)
  let A := Finset.univ.filter (fun S : Sub => S.Tannakian)
  obtain ⟨V,_,even,_⟩ := largest_even (⊥ : Sub) bot_le
  obtain ⟨S,hs,maximal⟩ := Finset.exists_max_image A fpDim
    ⟨V,Finset.mem_filter.mpr ⟨Finset.mem_univ _,even⟩⟩
  have t := (Finset.mem_filter.mp hs).2
  let := S.inheritedSymmetry t.1
  obtain ⟨G,g,f,⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp
    ((S.tannakian_iff t.1).mp t)
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : RigidCategory (FDRep k G) := FiniteGroupRepresentations.rigid k G
  have eq : S.fpDim = (Fintype.card G : ℝ) := by
    rw [fpDim,fusionGlobalFPDim_equivalence k e.equiv,FiniteGroupRepresentations.globalFPDim,
      Nat.card_eq_fintype_card]
  let j : LinearBraidedEmbedding k (FDRep k G) C :=
    { F := e.symm.equiv.functor ⋙ S.property.ι
      ff := e.symm.equiv.fullyFaithfulFunctor.comp S.property.fullyFaithfulι }
  exact ⟨G,g,inferInstance,j,fun T h => (maximal T
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans_eq eq⟩

theorem TannakianBound.transfer {n : ℕ} (h : TannakianBound k C n)
    {D : Type (u+1)} [CategoryTheory.Category.{u} D] [BraidedFusionCategory k D]
    [Fintype (SimpleClass D)] (e : LinearBraidedEquivalence k C D) :
    TannakianBound k D n := by
  intro S tan
  let := S.inheritedSymmetry tan.1
  let := SymmetricFusionCategory.ofExisting k S.Category
  let := SimpleClass.fintype k S.Category
  let j : LinearBraidedEmbedding k S.Category C :=
    { F := S.property.ι ⋙ e.symm.equiv.functor
      ff := S.property.fullyFaithfulι.comp e.symm.equiv.fullyFaithfulFunctor }
  have a := h _ (tannakian_image j ((S.tannakian_iff tan.1).mp tan))
  rw [FusionImage.fpDim] at a
  exact a

end CatLib.ClosedSimpleClasses
