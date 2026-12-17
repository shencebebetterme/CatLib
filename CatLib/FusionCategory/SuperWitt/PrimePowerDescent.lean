/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:27:09 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.OddDimension
public import CatLib.FusionCategory.Dimension.BurnsideSubcategory

/-! # Proper subcategories containing a specified simple in EGNO 9.15.6 -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] (s : SuperCenter k C)

include s in
/-- A simple with transparent adjoint is invertible in a slightly
degenerate category. The odd line has multiplicity zero in its adjoint. -/
theorem invertible_of_transparent_adjoint (Y : C) [Simple Y]
    (tr : ∀ V, Centralizes (Y ⊗ (Yᘁ : C)) V) : IsTensorInvertible Y := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply (tensor_dual_trivial_iff_invertible (k := k) Y).mp
  apply (ClosedSimpleClasses.trivial_property _).mp
  intro i ⟨f,hf⟩
  let := mono_of_nonzero_from_simple hf
  have central (V : C) : Centralizes i.rep V := by
    let := (tensorLeftAdjunction V (Vᘁ : C)).isRightAdjoint
    let : Mono (V ◁ f) := (tensorLeft V).map_mono f
    exact ((tr V).symm.of_mono_right f).symm
  rcases s.simple_iso_unit_or_odd i.rep central with u | odd
  · exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr u)
  · have pos := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨f,hf⟩
    rw [(Linear.homCongr k odd.some (Iso.refl _)).finrank_eq,s.oddLine_multiplicity_tensor_dual] at pos
    exact False.elim (lt_irrefl 0 pos)

/-- A noninvertible partner projectively centralizing X gives a proper
fusion subcategory containing X and the specified super center. -/
theorem exists_proper_containing_of_projective_partner (X Y : C) [Simple X] [Simple Y]
    (noninv : ¬ IsTensorInvertible Y) (pc : ProjectivelyCentralizes k X Y) :
    ∃ D : ClosedSimpleClasses k C, D < ⊤ ∧ D.property X ∧ s.F.essImage ≤ D.property := by
  let P : ObjectProperty C := fun Z => Z = Y ⊗ (Yᘁ : C)
  let D := centralizerClasses k P
  have desc : D.property = braidedCentralizer P := centralizerClasses_property k P
  refine ⟨D,lt_top_iff_ne_top.mpr ?_,?_,?_⟩
  · intro ht
    apply noninv (s.invertible_of_transparent_adjoint Y ?_)
    intro Z
    have mem : D.property Z := by rw [ht, ClosedSimpleClasses.property_top]; trivial
    rw [desc] at mem
    exact (mem _ rfl).symm
  · rw [desc]
    rintro _ rfl
    exact (projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y).1.mp pc
  · intro Z hz
    rw [desc]
    exact fun W _ => (s.transparent Z).mp hz W

end CatLib.SuperCenter
