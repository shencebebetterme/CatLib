/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Orthogonality
public import CatLib.FusionCategory.Indicators.OddMultiplicity
public import CatLib.FusionCategory.Indicators.PerronWeight

/-!
# The two indicator weights of a mixed involution

The fixed object is self-dual and its square contains the invertible
with multiplicity one. Its indicator is therefore paired with a
positive sign on the invertible in the trace formulas of S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C) (p : PivotalStructure C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

private theorem dual_iso (i : Fin 5) (h : dual o.parameters.dualSwap i = i) :
    Nonempty ((o.label i).rep ≅ (o.label i).repᘁ) := by
  have eq := o.dual_label i
  rw [h] at eq
  exact ⟨eqToIso (congrArg SimpleClass.rep eq) ≪≫ fusionDualClassRepIso ℂ _⟩

theorem invertible_indicator : secondIndicator p (o.label 1).rep = 1 := by
  have a := o.dual_iso 2 (by cases o.parameters.dualSwap <;> rfl)
  have e := o.dual_iso 1 (by cases o.parameters.dualSwap <;> rfl)
  apply secondIndicator_of_odd_square p a.some e.some
  change Odd (categoryTable ℂ o.label 2 2 1)
  rw [o.eq_table]
  exact ⟨0,rfl⟩

/-- Sum of indicators on the moving pair. -/
def movingSign : ℝ :=
  (secondIndicator p (o.label 3).rep + secondIndicator p (o.label 4).rep).re

/-- Indicator on the fixed object. -/
def fixedSign : ℝ := (secondIndicator p (o.label 2).rep).re

omit [Fintype (SimpleClass C)] in
private theorem sign_real (i : Fin 5) :
    ((secondIndicator p (o.label i).rep).re : ℂ) = secondIndicator p (o.label i).rep ∧
    -1 ≤ (secondIndicator p (o.label i).rep).re ∧ (secondIndicator p (o.label i).rep).re ≤ 1 := by
  rcases secondIndicator_simple p (o.label i).rep with h|h|h <;> norm_num [h]

omit [Fintype (SimpleClass C)] in
theorem sign_bounds : (-2 ≤ o.movingSign p ∧ o.movingSign p ≤ 2) ∧
    (-1 ≤ o.fixedSign p ∧ o.fixedSign p ≤ 1) := by
  refine ⟨?_,(o.sign_real p 2).2⟩
  rw [movingSign,Complex.add_re]
  constructor <;> linarith [(o.sign_real p 3).2.1,(o.sign_real p 3).2.2,
    (o.sign_real p 4).2.1,(o.sign_real p 4).2.2]

theorem moving_zero (s : o.parameters.dualSwap = true) : o.movingSign p = 0 := by
  have z (i : Fin 5) (ne : dual o.parameters.dualSwap i ≠ i) :
      secondIndicator p (o.label i).rep = 0 := by
    apply secondIndicator_of_not_selfDual
    rintro ⟨e⟩
    apply ne
    apply o.label.injective
    rw [o.dual_label]
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr
      ⟨fusionDualClassRepIso ℂ (o.label i) ≪≫ e.symm⟩
  rw [movingSign,z 3 (by rw [s]; decide),z 4 (by rw [s]; decide)]
  simp

theorem indicator_row {χ : R} (h : o.Positive χ) :
    ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) =
      2 + (o.movingSign p : ℂ) * o.entry χ 3 + (o.fixedSign p : ℂ) * o.entry χ 2 := by
  rw [← Equiv.sum_comp o.label]
  change ∑ i, secondIndicator p (o.label i).rep * o.entry χ i = _
  have u : secondIndicator p (o.label 0).rep = 1 := by
    rw [o.unit,secondIndicator_iso p (fusionUnitClassRepIso ℂ),secondIndicator_unit]
  rw [Fin.sum_univ_five,o.entry_unit,u,o.invertible_indicator p,show o.entry χ 1 = 1 from h,
    o.entry_pair h,movingSign,Complex.add_re,Complex.ofReal_add,fixedSign,
    (o.sign_real p 3).1,(o.sign_real p 4).1,(o.sign_real p 2).1]
  ring

/-- The same expression can be evaluated on either conjugate dimension row. -/
def weight (a b x z m : ℝ) := (2 + a*x + b*z)/m

section Spherical
variable (hs : p.IsSpherical) (hp : ∀ i : SimpleClass C,
    pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

theorem indicator_weight :
    (indicatorPerron p hs hp : ℂ) = (weight (o.movingSign p) (o.fixedSign p) o.w o.z D : ℂ) := by
  have h := o.indicator_row p o.positive_perron
  simp only [RingHom.comp_apply,Complex.ofRealHom_eq_coe,fusionFPCharacter_of] at h
  rw [indicatorPerron_val,h,weight]
  push_cast
  rfl

variable {o} (q : Orbit o)

theorem other_indicator_weight :
    q.σ (indicatorPerron p hs hp : ℂ) =
      (weight (o.movingSign p) (o.fixedSign p) q.otherW q.otherZ q.otherD : ℂ) := by
  have fixed (i : SimpleClass C) :
      q.σ (secondIndicator p i.rep) = secondIndicator p i.rep := by
    rcases secondIndicator_simple p i.rep with h|h|h <;> simp [h]
  have term (i : SimpleClass C) :
      q.σ (secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)) =
        secondIndicator p i.rep * twist q.σ (d) (GrothendieckRing.of i.rep) := by
    rw [map_mul,fixed]
    simp [twist]
  rw [indicatorPerron_val,map_div₀,map_sum,Finset.sum_congr rfl (fun i _ => term i),
    o.indicator_row p q.other_pos,q.other_entry_w,q.other_entry_z,← q.cast_otherD,weight]
  push_cast
  rfl

end Spherical
end CatLib.RankFive.InvolutionOrbit
