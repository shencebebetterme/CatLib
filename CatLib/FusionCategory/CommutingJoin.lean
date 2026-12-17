/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:47:55 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryLattice
public import CatLib.TensorCategory.Braided.Fusion
public import Mathlib.CategoryTheory.Retract

/-! # Joins of commuting fusion subcategories (EGNO 8.21.6)

Commutation on simples extends over finite direct sums. It allows the middle
two factors of a fourfold product to be interchanged without choosing a braiding.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- A monomorphism in a fusion category splits by injectivity of its domain. -/
def retractOfMono {A B : C} (f : A ⟶ B) [Mono f] : Retract A B := by
  let := FusionCategory.projective k A
  let := injective_of_projective A
  exact ⟨f, Injective.factorThru (𝟙 A) f, Injective.comp_factorThru ..⟩

private def tensorRetract {A B X Y : C} (p : Retract A X) (q : Retract B Y) : Retract (A ⊗ B) (X ⊗ Y) :=
  ⟨p.i ⊗ₘ q.i, p.r ⊗ₘ q.r, by simp only [tensorHom_comp_tensorHom, Retract.retract, id_tensorHom_id]⟩

private def dualRetract {A B : C} (p : Retract A B) : Retract (Aᘁ : C) (Bᘁ : C) :=
  ⟨p.rᘁ, p.iᘁ, by rw [← comp_rightAdjointMate, p.retract, rightAdjointMate_id]⟩

/-- Every simple of the first subcategory commutes, up to isomorphism, with
every simple of the second. No compatibility of the isomorphisms is required. -/
def CommutesOnSimples (S T : Sub) : Prop :=
  ∀ i j : SimpleClass C, S.mem i → T.mem j → Nonempty (i.rep ⊗ j.rep ≅ j.rep ⊗ i.rep)

omit [Fintype (SimpleClass C)] in
private theorem commutes_of_summands {A : C} (S : Sub)
    (h : ∀ i : SimpleClass C, S.mem i → Nonempty (A ⊗ i.rep ≅ i.rep ⊗ A))
    {X : C} (hX : S.property X) : Nonempty (A ⊗ X ≅ X ⊗ A) := by
  obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  have member (i : Fin n) : S.mem (v i) := by
    apply hX _ ⟨biproduct.ι V i ≫ e.inv, ?_⟩
    intro zero
    have z : biproduct.ι V i = 0 := (cancel_mono e.inv).mp (by simpa using zero)
    exact id_nonzero _ (by simpa [z] using (biproduct.ι_π_self V i).symm)
  exact ⟨(tensorLeft A).mapIso e ≪≫ (tensorLeft A).mapBiproduct V ≪≫
    biproduct.mapIso (fun i => (h _ (member i)).some) ≪≫
    ((tensorRight A).mapBiproduct V).symm ≪≫ (tensorRight A).mapIso e.symm⟩

omit [Fintype (SimpleClass C)] in
theorem CommutesOnSimples.objects {S T : Sub} (h : S.CommutesOnSimples T) {X Y : C}
    (hx : S.property X) (hy : T.property Y) : Nonempty (X ⊗ Y ≅ Y ⊗ X) := by
  apply commutes_of_summands T _ hy
  intro j hj
  apply Nonempty.map Iso.symm
  apply commutes_of_summands S _ hx
  exact fun i hi => (h i j hi hj).map Iso.symm

private def productClasses (S T : Sub) (h : S.CommutesOnSimples T) : Sub where
  mem i := ∃ (A B : C), S.property A ∧ T.property B ∧ Nonempty (Retract i.rep (A ⊗ B))
  unit := ⟨_, _, S.property.prop_unit, T.property.prop_unit, ⟨.ofIso (fusionUnitClassRepIso k ≪≫ (λ_ _).symm)⟩⟩
  mul i j l hi hj nz := by
    obtain ⟨A,B,ha,hb,⟨p⟩⟩ := hi
    obtain ⟨E,F,he,hf,⟨q⟩⟩ := hj
    obtain ⟨f, hn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hn
    let t : (A ⊗ B) ⊗ (E ⊗ F) ≅ (A ⊗ E) ⊗ (B ⊗ F) :=
      α_ A B (E ⊗ F) ≪≫ whiskerLeftIso A
        ((α_ B E F).symm ≪≫ whiskerRightIso (h.objects he hb).some.symm F ≪≫ α_ E B F) ≪≫
        (α_ A E (B ⊗ F)).symm
    exact ⟨_,_, ObjectProperty.prop_tensor ha he, ObjectProperty.prop_tensor hb hf,
      ⟨((retractOfMono (k := k) f).trans (tensorRetract p q)).trans (.ofIso t)⟩⟩
  dual i hi := by
    obtain ⟨A,B,ha,hb,⟨p⟩⟩ := hi
    let := simple_rightDual k i.rep
    let r := Retract.ofIso (SimpleClass.repOfIso (i.repᘁ : C))
    exact ⟨_,_,S.rightDual_mem ha,T.rightDual_mem hb,
      ⟨(r.trans (dualRetract p)).trans (.ofIso (rightDualTensorIso A B ≪≫ (h.objects (S.rightDual_mem ha) (T.rightDual_mem hb)).some.symm))⟩⟩

/-- A simple is in the join precisely when it is a summand of a product of
objects of the two subcategories. -/
theorem mem_sup_iff_product_of_commute (S T : Sub) (h : S.CommutesOnSimples T) (i : SimpleClass C) :
    (S ⊔ T).mem i ↔ ∃ (A B : C), S.property A ∧ T.property B ∧ Nonempty (Retract i.rep (A ⊗ B)) := by
  have l : S ≤ productClasses S T h := fun {j} hj =>
    ⟨_,_,(S.simple_rep j).mpr hj,T.property.prop_unit,⟨.ofIso (ρ_ _).symm⟩⟩
  have r : T ≤ productClasses S T h := fun {j} hj =>
    ⟨_,_,S.property.prop_unit,(T.simple_rep j).mpr hj,⟨.ofIso (λ_ _).symm⟩⟩
  refine ⟨fun hi => sup_le l r hi, ?_⟩
  rintro ⟨A,B,ha,hb,⟨p⟩⟩
  apply ((S ⊔ T).simple_rep i).mp
  exact (S ⊔ T).property.prop_of_mono p.i (ObjectProperty.prop_tensor
    ((property_le_iff S (S ⊔ T)).mpr le_sup_left _ ha) ((property_le_iff T (S ⊔ T)).mpr le_sup_right _ hb))

end CatLib.ClosedSimpleClasses

