/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:04:39 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransverseSimples

/-! # Recognizing transverse sections by simple constituents -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "A" => centralInductionObj k (𝟙_ C)
attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)

/-- For a transverse subcategory, equality of dimensions can be tested
by asking that every base simple occur under at least one selected label. -/
theorem transverse_dimension_iff (S : Sub) (tr : Transversal k S.property (A)) :
    S.fpDim = fusionGlobalFPDim (C := C) k ↔
      ∀ i : SimpleClass C, ∃ j, S.mem j ∧ (∃ f : i.rep ⟶ j.rep.1, f ≠ 0) := by
  let := S.fusionCategory
  let F := S.property.ι ⋙ Center.forget C
  let : F.Full := fullOn_iff.mp ((transversal_iff_fullOn k S.isTensor).mp tr)
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  constructor
  · intro d i
    let : F.IsEquivalence := forget_equivalence k S tr d
    let X := F.objPreimage i.rep
    let f := (F.objObjPreimageIso i.rep).inv
    have nz : f ≠ 0 := fun h => id_nonzero i.rep (by
      unfold f at h
      rw [← (F.objObjPreimageIso i.rep).inv_hom_id,h,zero_comp])
    have m := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨f,nz⟩
    change 0 < Module.finrank k (i.rep ⟶ (Center.forget C).obj X.obj) at m
    rw [hom_finrank_image k (Center.forget C)] at m
    obtain ⟨j,_,h⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp m
    obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right h)
    obtain ⟨b,hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left h)
    exact ⟨j,X.property j ⟨a,ha⟩,b,hb⟩
  intro cover
  let := FiniteAbelianCategory.finite_simples (k := k) (C := S.Category)
  let := Fintype.ofFinite (SimpleClass S.Category)
  have top : FusionImage.classes k F ff = ⊤ := by
    apply top_unique
    intro i _
    obtain ⟨j,hj,⟨f,n⟩⟩ := cover i
    exact FusionImage.constituent k F ff (X := ⟨j.rep,(S.simple_rep j).mpr hj⟩) f n
  have eq := FusionImage.fpDim k F ff
  rw [top,ClosedSimpleClasses.fpDim_top] at eq
  exact eq.symm

end CatLib.FusionCenter
