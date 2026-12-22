/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:03:59 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PrimePowerDescent
public import CatLib.FusionCategory.Grading.DisjointAdjoint
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory

/-! # Orthogonality of distinct s-simple subcategories

The free action of the odd line rules out its contribution to the
endomorphisms of a tensor product across two subcategories meeting in sVec.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (s : SuperCenter k C)
local notation "Sub" => ClosedSimpleClasses k C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles k C
variable {S T : ClosedSimpleClasses k C}

/-- Davydov–Nikshych–Ostrik, Definition 4.9, on the ambient simple labels. -/
structure SSimple (S : Sub) : Prop where
  center : E ≤ S
  nonpointed : ¬ S ≤ P
  simple : ∀ T : Sub, E ≤ T → T ≤ S → T = E ∨ T = S

include s in
theorem simple_tensor (h : S ⊓ T ≤ E) {a b : C} [Simple a] [Simple b]
    (ha : S.property a) (hb : T.property b) : Simple (a ⊗ b) := by
  apply (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
  let move := (tensorRightHomLinearEquiv k a b (bᘁ : C) (a ⊗ b)).trans
    ((Linear.homCongr k (Iso.refl _) (α_ a b (bᘁ : C))).trans
      (tensorLeftHomLinearEquiv k a a (aᘁ : C) (b ⊗ (bᘁ : C))).symm)
  let A := (aᘁ : C) ⊗ a
  let B := b ⊗ (bᘁ : C)
  let u := fusionUnitClass (C:=C) k
  have e := hom_finrank_map_eq_sum_simples k (𝟭 C) A B
  change Module.finrank k (A ⟶ B) = ∑ i : SimpleClass C,
    Module.finrank k (i.rep ⟶ B) * Module.finrank k (A ⟶ i.rep) at e
  rw [move.finrank_eq,e,Finset.sum_eq_single u]
  · unfold u A B
    rw [(Linear.homCongr k (fusionUnitClassRepIso (C := C) k) (Iso.refl _)).finrank_eq,
      ← (tensorRightHomLinearEquiv k (𝟙_ C) b (bᘁ : C) b).finrank_eq,
      (Linear.homCongr k (λ_ b) (Iso.refl b)).finrank_eq,
      (Linear.homCongr k (Iso.refl _) (fusionUnitClassRepIso (C := C) k)).finrank_eq,
      (tensorLeftHomLinearEquiv k a a (aᘁ : C) (𝟙_ C)).finrank_eq,
      (Linear.homCongr k (Iso.refl a) (ρ_ a)).finrank_eq,
      finrank_endomorphism_simple_eq_one k,finrank_endomorphism_simple_eq_one k,one_mul]
  · intro i _ ne
    rw [← simple_hom_finrank_swap k i.rep A]
    by_contra nz
    have z := mul_ne_zero_iff.mp nz
    have x : S.property A := ObjectProperty.prop_tensor (S.rightDual_mem ha) ha
    have y : T.property B := ObjectProperty.prop_tensor hb (T.rightDual_mem hb)
    have mem : (E).mem i := h ⟨x i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z.2)),
      y i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z.1))⟩
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    rcases s.simple_iso_unit_or_odd i.rep (fun V => mem V (by simp)) with iso|iso
    · exact ne (i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr iso))
    exact z.1 ((Linear.homCongr k iso.some (Iso.refl B)).finrank_eq.trans
      (s.oddLine_multiplicity_tensor_dual b))
  · simp

include s in
theorem SSimple.centralizes (t : SSimple T) (h : S ⊓ T ≤ E) :
    S ≤ T.centralizer := by
  have e : S ≤ T.adjoint.centralizer := by
    apply (property_le_iff ..).mp
    rw [centralizer,centralizerClasses_property,property_adjoint,
      braidedCentralizer_adjoint_eq_projective]
    intro X hx Y hy U V _ _ a b _ _
    let := simple_tensor s h (S.property.prop_of_mono a hx) (T.property.prop_of_mono b hy)
    exact exists_unit_smul_id (split_of_isAlgClosed C k _) (doubleBraiding U V)
  rcases t.simple (T.adjoint ⊔ E) le_sup_right (sup_le T.adjoint_le_self t.center) with eq|eq
  · exfalso
    apply t.nonpointed
    intro i hi
    apply s.invertible_of_transparent_adjoint i.rep
    have sub : T.adjoint ≤ E := le_sup_left.trans_eq eq
    have inc := (property_le_iff ..).mpr sub
    rw [property_adjoint,centralizer,centralizerClasses_property,property_top] at inc
    exact fun V => inc _ (fun _ _ _ a => a _ ⟨i.rep,(T.simple_rep _).mpr hi,
      inferInstance,⟨Iso.refl _⟩⟩) V trivial
  rw [← eq,centralizer_sup_mugerCenter]
  exact e

end CatLib.SuperWitt
