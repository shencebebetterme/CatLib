/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionExtension
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DiagramCenter
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DiagramSpectrum

/-! # The regular induction column in Theorem 7.2

The extension inputs are the normalized vacuum row, three rational row
parts and the twists of the 74-label datum, together with the cosets of
the actual tensor functor from the even category. Positivity and the
multiplicities of the induced unit are conclusions. The proof compares
the spectrum of central averaging and applies to either associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Diagram
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid fusionCategory_center

/-- Modular data in the CHEVIE order of §7.2, numbered from zero. -/
structure ExtensionData (E : Type*) [Category* E] [FusionCategory ℂ E] where
  p : PivotalStructure E
  spherical : p.IsSpherical
  e : Fin 74 ≃ SimpleClass (Center E)
  unit : e 8 = fusionUnitClass ℂ
  twisted : Bool
  z : ℂ
  prim : IsPrimitiveRoot z 60
  first : ∀ j, 120 * sphericalS p spherical (e 8) (e j) = weight j
  rows : ∀ i, i ≠ 0 → ∃ b : Fin 74 → ℤ, ∀ j, phase twisted j = 0 →
    120 * sphericalS p spherical (e (row i)) (e j) =
      (rational i j : ℂ) + b j * (Real.sqrt 5 : ℂ)
  twists : ∀ i, twistScalar ℂ (ribbonCenterOfSpherical ℂ p spherical) (e i) = z ^ phase twisted i

namespace ExtensionData
variable {C E : Type*} [Category.{0} C] [Category* E] [FusionCategory ℂ C] [FusionCategory ℂ E]
    (a : ExtensionData E)
local notation "R" => ribbonCenterOfSpherical ℂ a.p a.spherical
local notation "S" => sphericalS a.p a.spherical

theorem positive : HeckeCenter.Positive a.p a.spherical := by
  let := FusionCategory.center ℂ E
  let := BraidedFusionCategory.ofExisting ℂ (Center E)
  let := SimpleClass.fintype ℂ E
  let d := ∑ i : SimpleClass E, pivotalDimension ℂ a.p i.rep ^ 2
  have eq (j) : 120 * (ribbonSimpleDimension R (a.e j) / d) = (weight j : ℂ) := by
    have e := a.first j
    rw [a.unit] at e
    change 120 * ((R).sMatrix ℂ (fusionUnitClass ℂ) (a.e j) / d) = _ at e
    rw [ModularDimension.sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension] at e
    exact e
  have zero := eq 8
  have one : ribbonSimpleDimension R (fusionUnitClass ℂ) = 1 :=
    ribbonDimension_vacuum_over (C := Center E) ℂ R
  rw [a.unit,one] at zero
  apply (positiveRibbon_iff R).mpr
  intro j
  obtain ⟨i,rfl⟩ := a.e.surjective j
  refine ⟨_,div_pos (weight_pos i) (weight_pos 8),?_⟩
  rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast (weight_pos 8).ne'),← eq i,← zero]
  generalize ribbonSimpleDimension R (a.e i) = x
  generalize d = y
  ring

theorem entries (i : Fin 4) : ∃ b : Fin 74 → ℤ, ∀ j, phase a.twisted j = 0 →
    120 * S (a.e (row i)) (a.e j) = (rational i j : ℂ) + b j * (Real.sqrt 5 : ℂ) := by
  by_cases z : i = 0
  · subst i
    refine ⟨fun j => (vacuum j).2,fun j h => ?_⟩
    have old : exponent j = 0 := (support _ _ (h ▸ dvd_zero _)).1
    rw [show row 0 = 8 from rfl,a.first,weight]
    rw [(show ∀ k, exponent k = 0 → rational 0 k = (vacuum k).1 by decide +kernel) j old]
    push_cast
    rfl
  exact a.rows i z

theorem support_vacuum (i : Fin 74) (hi : Restriction.vacuum (a.e i) ≠ 0) :
    exponent i = 0 := by
  let := SimpleClass.fintype ℂ E
  let := Fintype.ofEquiv (Fin 74) a.e
  have t := Restriction.twist_fixed a.p R (centerBraidingTwist_induced a.p) (a.e i)
  rw [a.twists] at t
  have one := mul_right_cancel₀
    (show (Restriction.vacuum (a.e i) : ℂ) ≠ 0 by exact_mod_cast hi)
    (t.trans (one_mul _).symm)
  exact (support _ _ ((a.prim.pow_eq_one_iff_dvd _).mp one)).1

theorem vacuum_mass :
    ∑ i, weight i * (Restriction.vacuum (a.e i) : ℝ) = 120 := by
  let := SimpleClass.fintype ℂ E
  let := Fintype.ofEquiv (Fin 74) a.e
  have eq := Restriction.s_fixed a.p a.spherical R (centerBraidingTwist_induced a.p) (a.e 8)
  rw [← a.e.sum_comp] at eq
  change (∑ i, S (a.e 8) (a.e i) * (Restriction.vacuum (a.e i) : ℂ)) = _ at eq
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    ← a.first,mul_assoc,← Finset.mul_sum]
  rw [eq,a.unit,Restriction.vacuum_unit,Nat.cast_one,mul_one]

variable (H : HeckeRules C) (h : HeckeCenter C)
    (F : C ⥤ E) [F.Monoidal] [F.Additive]
    (g : Bool → E) (inv : ∀ j, Nonempty (g j ⊗ (g j)ᘁ ≅ 𝟙_ E))
    (l : SimpleClass C × Bool ≃ SimpleClass E)
    (cosets : ∀ i j, Nonempty ((l (i,j)).rep ≅ F.obj i.rep ⊗ g j))

include H h inv cosets in
theorem induction (i : Fin 74) : Restriction.vacuum (a.e i) = regular i := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ E
  let := Fintype.ofEquiv (Fin 29) h.e
  let := Fintype.ofEquiv (Fin 74) a.e
  refine induction_of_spectrum (fun j => Restriction.vacuum (a.e j))
    ?_ a.vacuum_mass a.support_vacuum ?_ i
  · rw [a.e.sum_comp (fun b => Restriction.vacuum b * Restriction.vacuum b),
      Restriction.vacuum_norm, Nat.card_congr l.symm,Nat.card_prod,Nat.card_congr H.e.symm]
    simp
  · intro j hj
    have scale := Restriction.averageUnit_scale F g inv l cosets
    obtain ⟨b,hb,eq⟩ := Restriction.quotient_transport
      h.p h.spherical (ribbonCenterOfSpherical ℂ h.p h.spherical) (centerBraidingTwist_induced h.p)
      a.p a.spherical R (centerBraidingTwist_induced a.p) (GrothendieckRing.fusionMap ℂ F)
      _ scale (a.e j) hj
    obtain ⟨x,rfl⟩ := h.e.surjective b
    have hx : h.m x ≠ 0 := hb
    have old : twistExponent x = 0 := by by_contra ne; exact hx (h.fixed.support x ne)
    obtain ⟨k,rfl⟩ :=
      (show ∀ y, twistExponent y = 0 → ∃ k, twistOne k = y by decide) x old
    rw [h.regular H] at hx
    refine ⟨k,hx,?_⟩
    change (Restriction.vacuum (a.e j) : ℂ) *
        sphericalS h.p h.spherical (fusionUnitClass ℂ) (h.e (twistOne k)) =
      Fintype.card Bool * (h.m (twistOne k) : ℂ) * S (fusionUnitClass ℂ) (a.e j) at eq
    rw [← a.unit,← h.unit,h.entry,h.regular H,Fintype.card_bool,Nat.cast_ofNat] at eq
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast,← a.first]
    linear_combination 60 * eq

/-- Construct the input to the four-row obstruction. -/
def toCenter : ExtensionCenter E where
  p := a.p
  spherical := a.spherical
  positive := a.positive
  e := a.e
  unit := a.unit
  twisted := a.twisted
  z := a.z
  prim := a.prim
  entries := a.entries
  twists := a.twists
  induction := a.induction H h F g inv l cosets

end ExtensionData
end CatLib.MoritaClassification.Diagram
