/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:53:21 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankThree.Moments.CenterFirstMoment
public import CatLib.FusionCategory.Indicators.RotationTraceBound
public import CatLib.FusionCategory.Center.RibbonCenter

/-! # Cyclic-order-three indicators in the near-group table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

private def gl : Fin 3 → Fin 4 := ![0,2,3]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) {m : ℕ}
    (tab : categoryTable ℂ e = nearGroupC3 m)

include tab in
private theorem group_mul (i j : Fin 3) :
    Nonempty ((e (gl i)).rep ⊗ (e (gl j)).rep ≅ (e (gl (i+j))).rep) := by
  apply iso_of_simple_multiplicities ℂ
  intro k
  obtain ⟨l,rfl⟩ := e.surjective k
  change categoryTable ℂ e (gl i) (gl j) l = _
  rw [tab]
  simp only [e.apply_eq_iff_eq]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl

include hu tab in
private theorem power_iso (X : C) (j : Fin 3) (iso : X ≅ (e (gl j)).rep) (n : ℕ) :
    Nonempty (tensorPowerObject X n ≅ (e (gl ((Fin.ofNat 3 n)*j))).rep) := by
  induction n with
  | zero =>
    change Nonempty (𝟙_ C ≅ (e (gl (0*j))).rep)
    rw [zero_mul]
    change Nonempty (𝟙_ C ≅ (e 0).rep)
    rw [hu]
    exact ⟨(fusionUnitClassRepIso ℂ).symm⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    have succ : Fin.ofNat 3 (n+1)=Fin.ofNat 3 n+1 := Fin.ext (by
      change (n+1)%3=(n%3+1)%3; omega)
    rw [succ,add_mul,one_mul,add_comm (Fin.ofNat 3 n*j) j]
    exact ⟨(iso ⊗ᵢ f) ≪≫ (group_mul e tab _ _).some⟩

variable [IsFusionCategory ℂ (Center C)]

include hu tab in
/-- In every positive degree, normalized induction of either nontrivial
group element has indicator zero off the multiples of three, and all its
Galois conjugates have absolute value at most one on the multiples of three. -/
theorem nearGroup_group_indicator (p : PivotalStructure C) (hs : p.IsSpherical)
    (dual : ∀ i, fusionDualClass ℂ (e i)=e (pairDual i))
    (j : Fin 4) (hj : j=2 ∨ j=3) (n : ℕ) (hn : 0<n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let E := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
    ‖σ (RankThree.inductionTwistTrace r (e j) n/E)‖ ≤ if 3∣n then 1 else 0 := by
  intro r E
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let X := ((e j).repᘁ : C)
  let t : Fin 3 := if j=2 then 2 else 1
  have label : pairDual j=gl t := by rcases hj with rfl|rfl <;> decide
  let := simple_rightDual ℂ (e j).rep
  have cl : SimpleClass.of X = e (gl t) := (dual j).trans (congrArg e label)
  let iso : X ≅ (e (gl t)).rep := (SimpleClass.repOfIso X).symm ≪≫ eqToIso (congrArg SimpleClass.rep cl)
  let T := cyclicRotationLinear ℂ p X s
  have tr : RankThree.inductionTwistTrace r (e j) (s+1) / E = LinearMap.trace ℂ _ T := by
    apply (div_eq_iff (sphericalGlobalDimension_ne_zero p hs)).mpr
    exact (induction_twist_trace_rotation p hs r (centerBraidingTwist_induced p) (e j).rep s).trans (mul_comm _ _)
  rw [tr]
  have b := finiteOrderTrace_norm_le_finrank T (Nat.succ_pos s)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) X s) σ
  have id0 : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ
  have dim := (Linear.homCongr ℂ id0.symm (power_iso e hu tab X t iso (s+1)).some).finrank_eq
  rw [simpleClass_hom_finrank ℂ,e.apply_eq_iff_eq] at dim
  rw [dim] at b
  have eq (v : Fin 3) : 0=gl (v*t) ↔ v=0 := by
    rcases hj with rfl|rfl <;> fin_cases v <;> decide
  have val : (Fin.ofNat 3 (s+1)=0) ↔ 3∣s+1 := by
    rw [←Fin.val_inj]
    exact Nat.dvd_iff_mod_eq_zero.symm
  simpa only [eq,val,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using b

end CatLib.RankFour
