import CatLib.TQFT.LinkInvariant
import CatLib.TQFT.FramingScalar
import CatLib.Models.Fibonacci
import CatLib.Models.FiniteGroupRepresentations.Dimension
import CatLib.FusionCategory.Pointed.Rank
import CatLib.FusionCategory.Center.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Explicit Hopf link calculations -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT.LinkDiagram

namespace CatLib.Fibonacci
open Label

local notation "scalar" => AlgEquiv.symm (TensorCategory.unitEndEquiv (k := ℂ) (C := Category))

/-- Close two positive crossings of `τ` directly in the fusion channels
`τ ⊗ τ ≅ 𝟙 ⊞ τ`. The vacuum and `τ` contributions sum to `-1`. -/
theorem hopf_tau_diagram :
    scalar (value (fun a : Label => (GradedVec.line ℂ a : Category)) ribbon
      (hopf (.of (.up tau)) (.of (.up tau)))) = -1 := by
  erw [value_hopf]
  change scalar (ribbon.positiveHopf tauLine tauLine) = -1
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := Category)).symm_apply_eq.mpr
  apply End.ext
  have e := recoupling.trace_doubleBraiding_line ribbon R channels_symmetric
    crossing_eq R_eq_zero_of_forbidden dimension trace_line tau tau
  have phases : ∑ c, R tau tau c * R tau tau c * dimension c = -1 := by
    rw [sum_labels]
    simp [R, braiding, allowed, dimension]
    grind [q_sq, u_sq]
  rw [phases] at e
  exact e

/-- Independently read the `τ,τ` entry of the computed modular matrix. -/
theorem hopf_tau_matrix :
    ribbon.sMatrix ℂ (GradedVec.simpleClassEquiv ℂ tau) (GradedVec.simpleClassEquiv ℂ tau) = -1 :=
  congrFun (congrFun sMatrix_eq tau) tau

example : scalar (ribbon.positiveHopf tauLine tauLine) =
    ribbon.sMatrix ℂ (GradedVec.simpleClassEquiv ℂ tau) (GradedVec.simpleClassEquiv ℂ tau) :=
  (recoupling.sMatrix_of_lines ribbon tau tau).symm

#print axioms hopf_tau_diagram
#print axioms hopf_tau_matrix

end CatLib.Fibonacci

namespace CatLib.CyclicCharge
set_option backward.isDefEq.respectTransparency false
open scoped FiniteGroupRepresentations

abbrev G := Multiplicative (ZMod 3)
abbrev C := FDRep ℂ G

/-- A simple charge with character `χ(a) = exp(2πia/3)`. -/
def charge : C :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (ZMod.stdAddChar (N := 3)).toMonoidHom)

theorem character (g : G) : charge.character g = ZMod.stdAddChar g.toAdd := by
  change LinearMap.trace ℂ ℂ (ZMod.stdAddChar g.toAdd • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

local instance : Simple charge := by
  apply (FDRep.simple_iff_char_is_norm_one _).mpr
  simp [character, ← AddChar.map_add_eq_mul, Nat.card_eq_fintype_card]

abbrev i := SimpleClass.of charge
abbrev X : C := i.rep

/-- The charge and its dual fuse to the vacuum, `X ⊗ Xᘁ ≅ 𝟙`. -/
def fuse : X ⊗ (Xᘁ : C) ≅ 𝟙_ C := by
  have h : fusionFPDim ℂ i.rep = 1 := by
    rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso charge),
      FiniteGroupRepresentations.fusionFPDim_eq_finrank]
    change (Module.finrank ℂ ℂ : ℝ) = 1
    simp
  have hi := tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [h, one_pow])
  have := (hi.pairing_isIso (Xᘁ : C)).2
  exact (asIso (η_ X (Xᘁ : C))).symm

/-- The charge differs from its dual since `χ(1)² ≠ 1`. -/
theorem distinct : ¬ Nonempty (X ≅ (Xᘁ : C)) := by
  rintro ⟨e⟩
  let a : G := Multiplicative.ofAdd 1
  have eq := congrFun (FDRep.char_iso ((Iso.refl X ⊗ᵢ e) ≪≫ fuse)) a
  rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_iso (SimpleClass.repOfIso charge),
    character, ← AddChar.map_add_eq_mul] at eq
  have one : (𝟙_ C).character a = 1 := by
    change LinearMap.trace ℂ ℂ LinearMap.id = _
    simp
  rw [one, ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one] at eq
  exact (by decide : (1 : ZMod 3) + 1 ≠ 0) (ZMod.injective_stdAddChar eq)

/-- In the symmetric representation category the double crossing cancels,
so the oriented Hopf closure evaluates to the vacuum trace `1`. -/
theorem hopf_dual : (symmetricRibbon C).positiveHopf X (Xᘁ : C) = 1 := by
  rw [RibbonStructure.positiveHopf, SymmetricCategory.symmetry,
    ← RibbonStructure.trace_conjugate _ fuse]
  simp [FusionCenter.ribbonTrace_id_unit]

/-- The dual row of the unnormalized matrix agrees with the oriented
closure for the charge `χ` and the opposite charge `χ⁻¹`. -/
theorem hopf_dual_matrix :
    (symmetricRibbon C).sMatrix ℂ (fusionDualClass ℂ i) i = 1 := by
  change hopfLinkMatrix ℂ (symmetricRibbon C) i i = 1
  rw [← RibbonStructure.positiveHopf_dual_left, RibbonStructure.positiveHopf_comm,
    hopf_dual, map_one]

example : value (fun j : SimpleClass C => j.rep) (symmetricRibbon C)
    (hopf (.of (.up i)) (.of (.down i))) = 1 := by
  rw [value_hopf]
  exact hopf_dual

#print axioms distinct
#print axioms hopf_dual
#print axioms hopf_dual_matrix

end CatLib.CyclicCharge
