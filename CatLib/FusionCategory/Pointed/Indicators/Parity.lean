/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:02:16 +08:00
-/
module

public import CatLib.GroupTheory.ParityPowers
public import CatLib.RepresentationTheory.Projective.IrrepGauge
public import CatLib.FusionCategory.Pointed.Indicators.TwistedDouble

/-! # Twisted-double indicators under inflation from an index-two quotient -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.Parity
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
open TwistedDouble
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] (H : Subgroup G) (two : H.index = 2)
    (ω : G → G → G → ℂˣ)

def root : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem root_mul : root * root = -1 := Units.ext Complex.I_mul_I

def gauge (g : G) (two : H.index = 2) :
    ProjectiveIrrep.Gauge (centralizerMultiplier ω g) (centralizerMultiplier (ω * sign H) g) where
  val x := if g ∉ H ∧ x.val ∉ H then root else 1
  one := by simp
  mul x y := by
    rw [centralizerMultiplier,centralizerMultiplier,multiplier H two,Subgroup.coe_mul,
      Subgroup.mul_mem_iff_of_index_two two,sign]
    by_cases hg : g ∈ H
    · simp [hg]
    by_cases hx : x.val ∈ H <;> by_cases hy : y.val ∈ H <;> simp [hg,hx,hy,root_mul,mul_comm]

def labels (two : H.index = 2) : SimpleLabel ω ≃ SimpleLabel (ω * sign H) :=
  Equiv.sigmaCongrRight fun c => (gauge H ω (classRep c) two).equiv

variable {ω} {g : G}
include two in
theorem character (π : ProjectiveIrrepClass (centralizerMultiplier ω g))
    (s : G) (e : g ∈ H ∨ s ∈ H) :
    leftCharacter (((gauge H ω g two).equiv π).out) s = leftCharacter π.out s := by
  let b := gauge H ω g two
  obtain ⟨u⟩ := b.out π
  unfold leftCharacter
  split
  · rename_i p
    let x : Subgroup.centralizer ({g} : Set G) :=
      ⟨s,Subgroup.mem_centralizer_singleton_iff.mpr p.symm⟩
    have eq : b.val x = 1 := by
      rcases e with e | e <;> simp [b,gauge,x,e]
    have comm (v : (b.equiv π).out.space) :
        u.equiv ((b.equiv π).out.action.act x v) = π.out.action.act x (u.equiv v) := by
      rw [u.comm]
      change (b.val x : ℂ) • π.out.action.act x (u.equiv v) = _
      rw [eq,Units.val_one,one_smul]
    apply trace_of_intertwiner u.equiv
    intro v
    apply (π.out.action.act x).injective
    change π.out.action.act x (u.equiv (((b.equiv π).out.action.act x).symm v)) =
      π.out.action.act x ((π.out.action.act x).symm (u.equiv v))
    rw [← comm,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · rfl

variable [Fintype G]

include two in
theorem value (π : ProjectiveIrrepClass (centralizerMultiplier ω g)) (m : ℕ) :
    doubleValue ((gauge H ω g two).equiv π).out m =
      (phase H g m : ℂ) * doubleValue π.out m := by
  rw [doubleValue,doubleValue,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i p
    have ep : (g*x)^m = x^m := by simpa only [zpow_natCast] using p
    have e : g ∈ H ∨ x^(m : ℤ) ∈ H := by
      rw [zpow_natCast,pow_mem H two]
      exact (test H two ep).imp_right Or.inr
    rw [character H two π _ e,correction H ω (comm_of_power_eq p)
      (Commute.self_zpow x (m : ℤ)).eq e,factor_mul,factor_mul,mul_div_mul_comm,
      ratio_eq H two ep,Units.val_mul]
    ac_rfl
  · rw [mul_zero]

local notation "R" => centerRibbon
set_option quotPrecheck false in
local notation "rot" => cyclicRotationLinear ℂ

/-- Proposition 6.2. The equivalence of simple labels preserves the flux.
The sign changes just in degrees 2 mod 4 at a flux outside the subgroup. -/
theorem parity (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (z : SimpleLabel ω) (l : ℕ) :
    let h' := cocycle H two h
    let a := centerClassification h n z
    let b := centerClassification h' (normalized H n) (labels H ω two z)
    LinearMap.trace ℂ _ (rot (R h').toBraidingTwist.toPivotal
      (b.repᘁ : Center (TwistedGradedVec _ h')) l) =
    (if classRep z.1 ∉ H ∧ (l+1) % 4 = 2 then (-1 : ℂ) else 1) *
      LinearMap.trace ℂ _ (rot (R h).toBraidingTwist.toPivotal
        (a.repᘁ : Center (TwistedGradedVec _ h)) l) := by
  dsimp only
  rw [double_label,double_label]
  have e := value H two z.2 (l+1)
  simp only [phase,apply_ite Units.val,Units.val_neg,Units.val_one] at e
  exact e

end CatLib.GroupIndicator.Parity
