/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:25:30 +08:00
-/
module

public import CatLib.Models.Ising.ChargeData
public import CatLib.Models.Ising.Witt
public import CatLib.FusionCategory.ModularHeight.IsingCharacter
public import CatLib.TensorCategory.Ribbon.ParameterizedData

/-! # The two ribbon structures of an Ising braiding

Double braiding with the fermion changes the sign on the spin line.
The fusion rules force every nontrivial tensor involution to have these
same components. This gives a bijection onto all ribbon structures of
the fixed braided category, and computes their modular data.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace ModularHeight.IsingNumbering
open RibbonStructure Ising
variable {X : Witt.Model ℂ} {r : RibbonStructure X.C} {θ : ℂ}
    (n : IsingNumbering X r θ)

/-- Monodromy with the fermion, regarded as an involution. -/
def parity : ↥(involutiveTensorAut X.C) := by
  let t := ofInvertible n.fermion.invertible
  have h : t * t = 1 := by
    unfold t
    rw [← ofInvertible_tensor, ofInvertible_congr _ isTensorInvertible_unit n.fermion.square.some]
    exact (ofInvertible_eq_one_iff _).mpr fun Y _ => Centralizes.unit_left Y
  refine ⟨t.val, t.property, (selfInverse_iff_square _).mpr (fun Y => ?_)⟩
  change t.app Y ≫ t.app Y = _
  rw [← mul_app, h, one_app]

theorem parity_ne_one : n.parity ≠ 1 := by
  intro h
  have eq : ofInvertible n.fermion.invertible = 1 := by
    have key := congrArg Subtype.val h
    exact Subtype.ext key
  have tr := (ofInvertible_eq_one_iff _).mp eq
  have u := unitClass_of_isSumOfTensorUnits ℂ (n.e 1) ((congrFun X.nd _).mp tr)
  exact n.fermion.ne_unit ⟨eqToIso (congrArg SimpleClass.rep u) ≪≫ fusionUnitClassRepIso ℂ⟩

theorem nontrivial_app (a : ↥(involutiveTensorAut X.C)) (ha : a ≠ 1) (i : Ising.Label) :
    a.val.asIso.hom.app (n.e i).rep = (spinSign true i : ℂ) • 𝟙 (n.e i).rep := by
  let t : TensorIdentityAut X.C := ⟨a.val, a.property.1⟩
  have ne : t ≠ 1 := by
    intro h
    have key := congrArg Subtype.val h
    exact ha (Subtype.ext key)
  have sq : t * t = 1 := by
    apply TensorIdentityAut.ext
    intro Y
    rw [mul_app,one_app]
    exact (selfInverse_iff_square a.val.asIso).mp a.property.2 Y
  change t.app _ = _
  rw [t.simpleScalar_spec ℂ, ising_character_of_involution n.e n.unit n.fixed.some t ne sq]
  simp [spinSign, apply_ite Units.val]

/-- The sign on the spin line runs through the full group of tensor involutions. -/
def signs : Bool ≃ ↥(involutiveTensorAut X.C) := by
  refine Equiv.ofBijective (fun b => if b then n.parity else 1) ⟨?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp [n.parity_ne_one, Ne.symm n.parity_ne_one]
  · intro a
    by_cases ha : a = 1
    · exact ⟨false, ha.symm⟩
    refine ⟨true, ?_⟩
    change n.parity = a
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    ext Y
    apply hom_ext_from_simple ℂ
    intro j f
    obtain ⟨i,rfl⟩ := n.e.surjective j
    change (n.e i).rep ⟶ Y at f
    erw [n.parity.val.asIso.hom.naturality f, a.val.asIso.hom.naturality f,
      n.nontrivial_app n.parity n.parity_ne_one, n.nontrivial_app a ha]

theorem signs_app (b : Bool) (i : Ising.Label) :
    (n.signs b).val.asIso.hom.app (n.e i).rep = (spinSign b i : ℂ) • 𝟙 (n.e i).rep := by
  cases b
  · change 𝟙 _ = (1 : ℂ) • 𝟙 _
    rw [one_smul]
    rfl
  · exact n.nontrivial_app n.parity n.parity_ne_one i

/-- Both choices of twist on this braided category, with no quotient by equivalences. -/
def ribbons : Bool ≃ RibbonStructure X.C := n.signs.trans (r.parameterize)

@[simp] theorem ribbons_false : n.ribbons false = r := by
  apply ext_twist
  apply Iso.ext
  ext Y
  exact Category.comp_id _

theorem ribbons_twist (b : Bool) (i : Ising.Label) :
    twistScalar ℂ (n.ribbons b) (n.e i) = (spinSign b i : ℂ) * ![1, -1, θ] i := by
  rw [← n.twist i]
  exact twistScalar_parameterize ℂ r (n.signs b) _ (n.signs_app b i)

theorem ribbons_dimension (p : PositiveRibbon r) (b : Bool) (i : Ising.Label) :
    ribbonSimpleDimensionOver ℂ (n.ribbons b) (n.e i) = (spinSign b i : ℂ) * dimension i := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  change ribbonTrace ℂ (r.parameterize (n.signs b)) _ _ = _
  rw [ribbonTrace_parameterize ℂ r _ (n.signs_app b i),
    ribbonTrace_id_eq_ribbonSimpleDimensionOver, numbered_ribbonDimension n p]

theorem ribbons_sMatrix (p : PositiveRibbon r) (b : Bool) (i j : Ising.Label) :
    (n.ribbons b).sMatrix ℂ (n.e i) (n.e j) =
      (spinSign b i : ℂ) * (spinSign b j : ℂ) * S i j := by
  rw [← numbered_sMatrix n p i j]
  exact sMatrix_parameterize ℂ r (n.signs b) _ _ (n.signs_app b i) (n.signs_app b j)

end ModularHeight.IsingNumbering

namespace Ising

/-- Both modular data with positive spin twist parameter `θ`. When `b` is true,
the spin dimension and the actual spin twist change sign simultaneously. -/
theorem exists_signed_data (θ : ℂ) (h : θ ^ 8 = -1) (b : Bool) :
    ∃ (X : Witt.Model ℂ) (r : RibbonStructure X.C) (e : Label ≃ SimpleClass X.C),
      r.IsModular ℂ ∧ e 0 = fusionUnitClass ℂ ∧
      (∀ i j, r.sMatrix ℂ (e i) (e j) = (spinSign b i : ℂ) * (spinSign b j : ℂ) * S i j) ∧
      ∀ i, twistScalar ℂ r (e i) = (spinSign b i : ℂ) * ![1, -1, θ] i := by
  let z : Charge := ⟨θ,h⟩
  let n := z.numbering
  exact ⟨z.model, n.ribbons b, n.e, (n.ribbons b).isModular_iff_isMugerNondegenerate.mpr z.model.nd,
    n.unit, n.ribbons_sMatrix z.positive b, n.ribbons_twist b⟩

end Ising
end CatLib
