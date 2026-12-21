/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:30:05 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.ProjectiveCenter
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A scalar-center obstruction to the Cartan rank formula -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [FiniteTensorCategory k C]

/-- The paper takes the simple index first and the projective index second. -/
def cartanOver (P : SimpleProjectiveCovers C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun i j => (P.cartan k j i : k)

theorem cartan_positive [CharZero k] [Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C) :
    0 < (cartanOver k P).rank := by
  let := RingCategory.simpleUnit (C := C) k
  let i := SimpleClass.of (𝟙_ C)
  let := (P.isCover i).epi
  have ne : 𝟙 (P.obj i) ≠ 0 := by
    intro bad
    apply id_nonzero i.rep
    apply (cancel_epi (P.π i)).mp
    rw [comp_id,comp_zero,← id_comp (P.π i),bad,zero_comp]
  have pos : 0 < P.cartan k i i :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,ne⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨(cartanOver k P).col i, Submodule.subset_span ⟨i,rfl⟩⟩,fun eq => ?_⟩
  exact (Nat.cast_ne_zero.mpr pos.ne' : (P.cartan k i i : k) ≠ 0)
    (congrFun (congrArg Subtype.val eq) i)

variable [IsAlgClosed k] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    {D : C} (d : IsTensorInvertible D) (v : Normalization k a D)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)

include d in
/-- If the action of the center on the unit is faithful, a nonzero
integrated central element would exhibit the unit as a retract of a projective. -/
theorem integrated_center_zero (nss : ¬∀ X : C, IsFiniteSemisimple X)
    (detect : ∀ f : 𝟭 C ⟶ 𝟭 C, f.app (𝟙_ C) = 0 → f = 0) :
    Module.finrank k (𝟙_ C ⟶ integrated k a v.element (A)) = 0 := by
  by_contra bad
  obtain ⟨b,hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero bad)
  let f := b ≫ inclusion k a v.element (A)
  have ne : f ≠ 0 := fun e => hb ((cancel_mono (inclusion k a v.element (A))).mp
    (e.trans zero_comp.symm))
  have nz : f ≫ a.counit.app (𝟙_ C) ≠ 0 := by
    intro zero
    apply ne
    apply (centralElements k a).injective
    rw [map_zero]
    apply ObjectProperty.hom_ext
    exact detect (centralElements k a f).hom (by rw [centralElements_apply,operate_one];exact zero)
  obtain ⟨Q,hQ,i,j,eq⟩ := (through_iff k a d v f).mpr ⟨b,rfl⟩
  let := RingCategory.simpleUnit (C := C) k
  let := isIso_of_hom_simple (X := 𝟙_ C) (Y := 𝟙_ C) nz
  let r : Retract (𝟙_ C) Q := ⟨i,j ≫ a.counit.app (𝟙_ C) ≫ inv (f ≫ a.counit.app (𝟙_ C)),
    by rw [← assoc,eq,← assoc,IsIso.hom_inv_id]⟩
  exact nss ((projective_unit_iff_semisimple k).mp r.projective)

end CatLib.FusionCenter.Integrals
