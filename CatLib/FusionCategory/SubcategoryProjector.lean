/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:50:27 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Center.CentralEnd

/-! # The projector onto a collection of simple summands

In a split fusion category, a set of simple classes defines a natural
idempotent on the identity functor. For a fusion subcategory this idempotent
commutes with left tensoring by each of its objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

/-- Projection onto all isotypic components in a specified set of simple classes. -/
def simpleSupportProjector (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (P : SimpleClass C → Prop) : 𝟭 C ⟶ 𝟭 C :=
  (natTransSimpleEquiv k (𝟭 C) (𝟭 C)).symm (fun i => if P i then 𝟙 _ else 0)

theorem simpleSupportProjector_rep (P : SimpleClass C → Prop) (i : SimpleClass C) :
    (simpleSupportProjector k P).app i.rep = if P i then 𝟙 _ else 0 :=
  congrFun ((natTransSimpleEquiv k (𝟭 C) (𝟭 C)).apply_symm_apply _) i

/-- Projecting a map from a simple either fixes or annihilates it. -/
theorem comp_simpleSupportProjector (P : SimpleClass C → Prop) {X : C} (i : SimpleClass C) (f : i.rep ⟶ X) :
    f ≫ (simpleSupportProjector k P).app X = if P i then f else 0 := by
  have h := (simpleSupportProjector k P).naturality f
  change f ≫ _ = _ ≫ f at h
  rw [h, simpleSupportProjector_rep]
  split <;> simp

theorem simpleSupportProjector_idempotent (P : SimpleClass C → Prop) :
    simpleSupportProjector k P ≫ simpleSupportProjector k P = simpleSupportProjector k P := by
  apply (natTransSimpleEquiv k (𝟭 C) (𝟭 C)).injective
  funext i
  change (simpleSupportProjector k P).app i.rep ≫ (simpleSupportProjector k P).app i.rep =
    (simpleSupportProjector k P).app i.rep
  simp only [simpleSupportProjector_rep]
  split <;> simp

namespace ClosedSimpleClasses
variable (S : ClosedSimpleClasses k C)

/-- The supported objects are exactly the objects fixed by the support projector. -/
theorem supportProjector_eq_id_iff (X : C) :
    (simpleSupportProjector k S.mem).app X = 𝟙 X ↔ S.property X := by
  constructor
  · intro h i ⟨f,hf⟩
    change S.mem i
    by_contra hn
    exact hf (by simpa [h, hn] using comp_simpleSupportProjector S.mem i f)
  · intro h
    apply hom_ext_from_simple k
    intro i f
    by_cases hf : f = 0
    · simp [hf]
    · simp [comp_simpleSupportProjector, show S.mem i from h i ⟨f,hf⟩]

variable [Fintype (SimpleClass C)]

/-- Left tensoring by a supported object preserves both the supported and the
complementary simple summands. -/
theorem supportProjector_tensor_left {U : C} (hU : S.property U) (X : C) :
    (simpleSupportProjector k S.mem).app (U ⊗ X) = U ◁ (simpleSupportProjector k S.mem).app X := by
  let p := simpleSupportProjector k S.mem
  have hrep (i : SimpleClass C) : p.app (U ⊗ i.rep) = U ◁ p.app i.rep := by
    by_cases hi : S.mem i
    · rw [(S.supportProjector_eq_id_iff _).mpr (ObjectProperty.prop_tensor hU ((S.simple_rep i).mpr hi)),
        (S.supportProjector_eq_id_iff _).mpr ((S.simple_rep i).mpr hi)]
      exact (whiskerLeft_id U i.rep).symm
    · have zero : p.app (U ⊗ i.rep) = 0 := by
        apply hom_ext_from_simple k
        intro j f
        rw [comp_simpleSupportProjector S.mem (X := U ⊗ i.rep) j f, comp_zero]
        split
        next hj =>
          by_contra nz
          let e := tensorLeftHomLinearEquiv k j.rep U (Uᘁ : C) i.rep
          have ne : e.symm f ≠ 0 := fun eq => nz (e.symm.map_eq_zero_iff.mp eq)
          let := epi_of_nonzero_to_simple ne
          exact hi ((S.simple_rep i).mp (S.property.prop_of_epi (e.symm f)
            (ObjectProperty.prop_tensor (S.rightDual_mem hU) ((S.simple_rep j).mpr hj))))
        next => rfl
      rw [zero, simpleSupportProjector_rep, ite_eq_right hi, MonoidalPreadditive.whiskerLeft_zero]
  apply map_ext_simple k (tensorLeft U)
  intro i f
  change U ◁ f ≫ p.app (U ⊗ X) = U ◁ f ≫ U ◁ p.app X
  have nat := p.naturality (U ◁ f)
  change U ◁ f ≫ _ = p.app (U ⊗ i.rep) ≫ U ◁ f at nat
  rw [nat, hrep, ← whiskerLeft_comp, ← whiskerLeft_comp]
  exact congrArg (U ◁ ·) (p.naturality f).symm

end ClosedSimpleClasses
end CatLib
