/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:26:40 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.OddDimension
public import CatLib.FusionCategory.ExactFactorization

/-! # Simple mixed products over the fermionic center -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory Limits FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (s : SuperCenter k C)
local notation "Sub" => ClosedSimpleClasses k C
include s
set_option backward.isDefEq.respectTransparency false
omit [Fintype (SimpleClass C)] in
/-- The transparent part of the support of X ⊗ X* consists only of the unit. -/
theorem transparent_support (X : C) [Simple X] (i : SimpleClass C)
    (tr : i ∈ (⊤ : Sub).centralizer) (nz : 0 < Module.finrank k (i.rep ⟶ X ⊗ (Xᘁ : C))) : i = fusionUnitClass k := by
  let := FusionCategory.simpleUnit (C := C) k
  change braidedCentralizer (⊤ : Sub).property i.rep at tr
  rw [property_top] at tr
  rcases s.simple_iso_unit_or_odd i.rep (fun Y => tr Y trivial) with a|a
  · exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr a)
  have z := (Linear.homCongr k a.some (Iso.refl (X ⊗ (Xᘁ : C)))).finrank_eq
  rw [s.oddLine_multiplicity_tensor_dual] at z
  exact (nz.ne' z).elim

/-- Rigidity moves the endomorphism space to Hom(X* ⊗ X, Y ⊗ Y*).
Only the unit can contribute, even though the intersection can contain sVec. -/
theorem simple_mixed {S T : Sub} (le : S ⊓ T ≤ (⊤ : Sub).centralizer)
    {X Y : C} [Simple X] [Simple Y] (hx : S.property X) (hy : T.property Y) :
    Simple (X ⊗ Y) := by
  apply (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
  let A := (Xᘁ : C) ⊗ X
  let B := Y ⊗ (Yᘁ : C)
  have ha : S.property A := ObjectProperty.prop_tensor (S.rightDual_mem hx) hx
  have hb : T.property B := ObjectProperty.prop_tensor hy (T.rightDual_mem hy)
  let move := (tensorRightHomLinearEquiv k X Y (Yᘁ : C) (X ⊗ Y)).trans
    ((Linear.homCongr k (Iso.refl _) (α_ X Y (Yᘁ : C))).trans
      (tensorLeftHomLinearEquiv k X X (Xᘁ : C) B).symm)
  let u := fusionUnitClass (C := C) k
  have h := hom_finrank_map_eq_sum_simples k (𝟭 C) A B
  change Module.finrank k (A ⟶ B) = ∑ i : SimpleClass C,
    Module.finrank k (i.rep ⟶ B) * Module.finrank k (A ⟶ i.rep) at h
  rw [move.finrank_eq,h,Finset.sum_eq_single u]
  · rw [(Linear.homCongr k (fusionUnitClassRepIso (C := C) k) (Iso.refl B)).finrank_eq,
      (Linear.homCongr k (Iso.refl A) (fusionUnitClassRepIso (C := C) k)).finrank_eq]
    unfold A B
    rw [← (tensorRightHomLinearEquiv k (𝟙_ C) Y (Yᘁ : C) Y).finrank_eq,
      (Linear.homCongr k (λ_ Y) (Iso.refl Y)).finrank_eq,
      (tensorLeftHomLinearEquiv k X X (Xᘁ : C) (𝟙_ C)).finrank_eq,
      (Linear.homCongr k (Iso.refl X) (ρ_ X)).finrank_eq,
      finrank_endomorphism_simple_eq_one k X,finrank_endomorphism_simple_eq_one k Y,one_mul]
  · intro i _ ne
    rw [← simple_hom_finrank_swap k i.rep A]
    by_contra bad
    obtain ⟨b,a⟩ := mul_ne_zero_iff.mp bad
    exact ne (s.transparent_support Y i (le
      ⟨ha i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero a)),
       hb i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero b))⟩) (Nat.pos_of_ne_zero b))
  · simp

theorem projective {S T : Sub} (le : S ⊓ T ≤ (⊤ : Sub).centralizer)
    {A B : C} (ha : S.property A) (hb : T.property B) : ProjectivelyCentralizes k A B := by
  intro X Y _ _ i j _ _
  let := s.simple_mixed le (S.property.prop_of_mono i ha) (T.property.prop_of_mono j hb)
  obtain ⟨a,e⟩ := endomorphism_simple_eq_smul_id k (doubleBraiding X Y).hom
  have nz : a ≠ 0 := by
    intro z
    rw [z, zero_smul] at e
    exact id_nonzero (X ⊗ Y) (by rw [← (doubleBraiding X Y).hom_inv_id, ← e, zero_comp])
  exact ⟨Units.mk0 a nz, e.symm⟩
end CatLib.SuperCenter
