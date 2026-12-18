/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:21:51 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Verlinde
public import CatLib.FusionCategory.SuperWitt.TransparentSimples

/-! # The fermionic quotient of a slightly degenerate ribbon category -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- The odd line has order two and negative crossing. -/
theorem oddLine : IsFermion (SVec.oddLine ℂ) := by
  refine ⟨?_, SVec.oddLine_crossing ℂ⟩
  let := FusionCategory.simpleUnit (C := SVec ℂ) ℂ
  let h := SVec.oddLine_invertible ℂ
  let := h.simple
  let := (h.tensor h).simple
  exact (SVec.simple_iso_unit_or_odd ℂ _).resolve_right
    (SVec.oddLine_tensor_not_iso ℂ (𝟭 (SVec ℂ)) (SVec.oddLine ℂ) (centralizes_of_symmetric _ _))

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  {r : RibbonStructure C}

theorem transport {X Y : C} (h : IsFermion Y) (e : X ≅ Y) : IsFermion X := by
  refine ⟨⟨(e ⊗ᵢ e) ≪≫ h.square.some⟩, ?_⟩
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← braiding_naturality, h.crossing]
  simp

/-- No extension or splitting is needed to form this sector. -/
def ofSuperCenter (s : SuperCenter ℂ C) (hr : PositiveRibbon r) : Sector r := by
  let X := s.F.obj (SVec.oddLine ℂ)
  have h : IsFermion X := oddLine.map s.F
  let := h.simple
  let f := SimpleClass.of X
  let e : f.rep ≅ X := SimpleClass.repOfIso X
  refine ⟨hr, f, transport h e, fun i => ?_⟩
  constructor
  · intro hi
    rcases s.simple_iso_unit_or_odd i.rep hi with a | b
    · let := FusionCategory.simpleUnit (C := C) ℂ
      exact Or.inl (i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr a))
    · exact Or.inr (i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr b))
  · intro hi
    apply (s.transparent _).mp
    rcases hi with rfl | rfl
    · exact ⟨𝟙_ _,⟨(Functor.Monoidal.εIso s.F).symm ≪≫ (fusionUnitClassRepIso ℂ).symm⟩⟩
    · exact ⟨_,⟨e.symm⟩⟩

theorem exists_sector (s : IsSlightlyDegenerate ℂ C) (hr : PositiveRibbon r) :
    Nonempty (Sector r) := ⟨ofSuperCenter s.some hr⟩

end CatLib.Fermionic
