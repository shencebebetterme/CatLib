/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:52:38 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.Witt.Anisotropic

/-! # Maximal condensable algebras and anisotropy

The embedding order detects whether a second condensation is possible.
This works for a degenerate braiding as well. Composing with any nontrivial
local condensation at least doubles the original algebra dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory CondensableAlgebraClass

set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- Maximality for the algebra embedding order is equivalent to complete
anisotropy after condensation. -/
theorem anisotropic_iff_maximal :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    IsCompletelyAnisotropic k (LocalModules A) ↔ IsMax (of h) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  constructor
  · intro anis D
    refine Quotient.inductionOn D ?_
    intro E le
    have hE : IsConnectedEtaleAlgebraObject k E.obj.X := E.property
    by_contra bad
    obtain ⟨⟨u, hu⟩, strict⟩ := (of_lt_of_iff h hE).mp (lt_of_le_not_ge le bad)
    let := hE.1.1
    obtain ⟨e⟩ := anis (fromExtension u).X (fromExtension_connectedEtale k A u hE)
    have dim : fusionFPDim k (fromExtension u).X = 1 :=
      (fusionFPDim_iso k ((Mon.forget _).mapIso e.symm)).trans (fusionFPDim_unit k)
    have eq : fusionFPDim k E.obj.X = fusionFPDim k A * fusionFPDim k (fromExtension u).X :=
      fpDim_carrier k A h (fromExtension u).X
    rw [dim, mul_one] at eq
    exact strict.ne eq.symm
  · intro maximal B m hb
    by_contra nontrivial
    let := hb.1.1
    let V := (ambientAlgebra A).obj (CommMon.mk B)
    have hv : IsConnectedEtaleAlgebraObject k V.X :=
      (ambientAlgebra_connectedEtale_iff k A h.1.2 (CommMon.mk B)).mpr hb
    let f := extensionMap A (CommMon.mk B)
    have big := two_le_fusionFPDim_of_nontrivial_algebra k B hb.not_isZero nontrivial
    have eq : fusionFPDim k V.X = fusionFPDim k A * fusionFPDim k B := fpDim_carrier k A h B
    have strict : of h < of hv := (of_lt_of_iff h hv).mpr
      ⟨⟨f.hom.hom, f.hom.isMonHom_hom⟩, by
        rw [eq]
        exact lt_mul_of_one_lt_right (fusionFPDim_pos_of_nonzero k A h.not_isZero)
          (lt_of_lt_of_le one_lt_two big)⟩
    exact strict.not_ge (maximal strict.le)

end CatLib.LocalModules
