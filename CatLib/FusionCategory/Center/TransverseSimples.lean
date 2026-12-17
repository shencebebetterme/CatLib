/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:48:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidingEquiv

/-! # Testing transversality on nonunit simple labels -/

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

/-- The induced unit has multiplicity one at the unit. Other simple
labels of the subcategory must have multiplicity zero. -/
theorem transversal_iff_simple (S : ClosedSimpleClasses k (Center C)) :
    Transversal k S.property (A) ↔
      ∀ i, S.mem i → i ≠ fusionUnitClass k → Module.finrank k (i.rep.1 ⟶ 𝟙_ C) = 0 := by
  have adj (X : ZC) : Module.finrank k (X ⟶ A) = Module.finrank k (X.1 ⟶ 𝟙_ C) :=
    (adjointHomLinearEquiv k (inductionAdjunction (C := C) k).2 X (𝟙_ C)).finrank_eq
  let u := fusionUnitClass (C := ZC) k
  have unit (i : SimpleClass ZC) : Module.finrank k (i.rep ⟶ 𝟙_ ZC) = if i = u then 1 else 0 :=
    ((Linear.homCongr k (Iso.refl i.rep) (fusionUnitClassRepIso k).symm).finrank_eq).trans
      (simpleClass_hom_finrank k i u)
  constructor
  · intro tr i hi ne
    rw [← adj, tr _ ((S.simple_rep i).mpr hi),unit,ite_eq_right ne]
  intro off X x
  rw [show Module.finrank k (X ⟶ A) = _ from finrank_hom_from_image k (𝟭 ZC) X (A),
    show Module.finrank k (X ⟶ 𝟙_ ZC) = _ from finrank_hom_from_image k (𝟭 ZC) X (𝟙_ ZC)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases n : Module.finrank k (i.rep ⟶ X) = 0
  · rw [n,zero_mul,zero_mul]
  have hi := x i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero n))
  apply congrArg (fun m => Module.finrank k (i.rep ⟶ X) * m)
  change Module.finrank k (i.rep ⟶ A) = Module.finrank k (i.rep ⟶ 𝟙_ ZC)
  rw [adj,unit]
  split
  · subst i
    let := FusionCategory.simpleUnit (C := C) k
    let e : u.rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso (fusionUnitClassRepIso k)
    exact (Linear.homCongr k e (Iso.refl _)).finrank_eq.trans
      (finrank_endomorphism_simple_eq_one k (𝟙_ C))
  · exact off i hi ‹_›

end CatLib.FusionCenter
