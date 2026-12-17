/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:03:34 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.FusionCategory.Finiteness.Transformations
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Counting pivotal structures

For any right rigid monoidal category and pivot `p`, the ratio
`q ≫ p⁻¹` gives a bijection between pivots and tensor automorphisms of
the identity. In a fusion category the number of such automorphisms
is at most the rank, by independence of monoidal transformations.

See EGNO, *Tensor Categories*, §4.7 and ENO, *On fusion categories*, §2.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
namespace PivotalStructure

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Precompose `p : 𝟭 C ≅ (−)ᘁᘁ` with a tensor automorphism. -/
def modify (p : PivotalStructure C) (s : TensorIdentityAut C) : PivotalStructure C where
  iso := s.val.asIso ≪≫ p.iso
  tensor X Y := by
    change s.app (X ⊗ Y) ≫ p.iso.hom.app (X ⊗ Y) =
      ((s.app X ≫ p.iso.hom.app X) ⊗ₘ (s.app Y ≫ p.iso.hom.app Y)) ≫ _
    rw [s.app_tensor,p.tensor,← tensorHom_comp_tensorHom,Category.assoc]

/-- Both pivots use the same comparison `Xᘁᘁ ⊗ Yᘁᘁ ≅ (X ⊗ Y)ᘁᘁ`,
so the ratio `q ≫ p⁻¹` is monoidal. -/
def ratio (p q : PivotalStructure C) : TensorIdentityAut C := by
  let s := q.iso ≪≫ p.iso.symm
  refine ⟨⟨s⟩,show s.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ (q.iso.hom.app (𝟙_ C) ≫ p.iso.inv.app (𝟙_ C)) = 𝟙 _
    rw [pivotal_unit_component q,← pivotal_unit_component p,p.iso.hom_inv_id_app,Category.id_comp]
  · intro X Y
    change 𝟙 _ ≫ (q.iso.hom.app (X ⊗ Y) ≫ p.iso.inv.app (X ⊗ Y)) =
      ((q.iso.hom.app X ≫ p.iso.inv.app X) ⊗ₘ (q.iso.hom.app Y ≫ p.iso.inv.app Y)) ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    apply (cancel_mono (p.iso.hom.app (X ⊗ Y))).mp
    rw [Category.assoc,p.iso.inv_hom_id_app,Category.comp_id,p.tensor,q.tensor,
      ← Category.assoc,tensorHom_comp_tensorHom]
    simp

/-- Choosing a single pivot identifies all pivotal structures with `Aut⊗(𝟭 C)`. -/
def parameterize (p : PivotalStructure C) : TensorIdentityAut C ≃ PivotalStructure C where
  toFun := p.modify
  invFun := p.ratio
  left_inv s := by
    apply TensorIdentityAut.ext
    intro X
    change (s.app X ≫ p.iso.hom.app X) ≫ p.iso.inv.app X = _
    rw [Category.assoc,p.iso.hom_inv_id_app]
    exact Category.comp_id _
  right_inv q := by
    have e : (p.modify (p.ratio q)).iso = q.iso := by
      apply Iso.ext
      ext X
      change (q.iso.hom.app X ≫ p.iso.inv.app X) ≫ p.iso.hom.app X = _
      simp
    exact (show ∀ a b : PivotalStructure C, a.iso = b.iso → a = b by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl) _ _ e

end PivotalStructure

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

include k in
/-- The group `Aut⊗(𝟭 C)` has order at most the rank of `C`. -/
theorem card_tensorIdentityAut_le :
    Nat.card (TensorIdentityAut C) ≤ Nat.card (SimpleClass C) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := finite_monoidalTransformations k (𝟭 C) (𝟭 C)
  let f : TensorIdentityAut C → {a : 𝟭 C ⟶ 𝟭 C // a.IsMonoidal} :=
    fun s => ⟨s.val.asIso.hom,s.property⟩
  have inj : Function.Injective f := fun _ _ e =>
    TensorIdentityAut.ext fun X => NatTrans.congr_app (congrArg Subtype.val e) X
  apply (Nat.card_le_card_of_injective f inj).trans
  apply (card_monoidalTransformations_le k (𝟭 C) (𝟭 C)).trans
  simp [finrank_endomorphism_simple_eq_one k,Nat.card_eq_fintype_card]

include k in
/-- The set of actual pivotal structures is finite, even when it is empty. -/
theorem finite_pivotalStructures : Finite (PivotalStructure C) := by
  cases isEmpty_or_nonempty (PivotalStructure C) with
  | inl h => exact inferInstance
  | inr h =>
    let := finite_tensorIdentityAut k C
    exact Finite.of_equiv _ h.some.parameterize

include k in
/-- A fusion category of rank `r` admits at most `r` pivotal structures. -/
theorem card_pivotalStructures_le :
    Nat.card (PivotalStructure C) ≤ Nat.card (SimpleClass C) := by
  cases isEmpty_or_nonempty (PivotalStructure C) with
  | inl h => simp
  | inr h =>
    rw [← Nat.card_congr h.some.parameterize]
    exact card_tensorIdentityAut_le k C

end CatLib
