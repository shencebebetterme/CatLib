/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:30 +08:00
-/
module

public import CatLib.Classification.RankFive.MixedInvolution
public import CatLib.FusionCategory.ModularHeight.IsingPairSplit
public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.CategoryTheory.Semisimple.HomMultiplicity

/-!
# Condensing the transparent involution in the mixed rank-five case

The fixed noninvertible splits into two different simple modules with
equal dimensions. The moving pair gives one simple module. Together
with the regular module these exhaust the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.MixedInvolution
open CategoryTheory MonoidalCategory ClosedSimpleClasses Limits TensorCategory
open scoped Classical
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (m : MixedInvolution C)
local notation "P" => invertibles ℂ C
set_option quotPrecheck false
local notation "L" => m.label
local notation "X" => ((L) 2).rep
local notation "Y" => ((L) 3).rep
local notation "W" => ((L) 4).rep
local notation "g" => ((L) 1).rep

include m in
theorem pointed_dimension : (P).fpDim = 2 := by
  rw [fpDim_eq_sum,Finset.sum_filter,← Equiv.sum_comp (L)]
  have h (i : Fin 5) : (P).mem ((L) i) ↔ i = 0 ∨ i = 1 := m.inv i
  simp_rw [h]
  norm_num [Fin.sum_univ_five,
    fusionFPDim_rep_of_invertible ℂ ((L) 0) ((m.inv 0).mpr (by decide)),
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point]

/-- The algebra obtained from the transparent subgroup has underlying
object equal to the sum of the unit and the nonidentity invertible. -/
theorem algebra_iso {A : C} [MonObj A] (et : IsConnectedEtaleAlgebraObject ℂ A)
    (pt : (P).property A) (d : fusionFPDim ℂ A = 2) :
    Nonempty (A ≅ (𝟙_ C) ⊞ g) := by
  let t (i : Fin 5) := Module.finrank ℂ (((L) i).rep ⟶ A)
  let eu : ((L) 0).rep ≅ 𝟙_ C := (eqToIso (congrArg SimpleClass.rep m.unit)) ≪≫
    fusionUnitClassRepIso ℂ
  have u : t 0 = 1 :=
    (Linear.homCongr ℂ eu (Iso.refl _)).finrank_eq.trans et.2
  have z (i : Fin 5) (h : i ≠ 0) (h' : i ≠ 1) : t i = 0 := by
    by_contra n
    have mem := pt ((L) i) (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero n))
    exact ((m.inv i).mp mem).elim h h'
  have h0 := fusionFPDim_rep_of_invertible ℂ ((L) 0) ((m.inv 0).mpr (by decide))
  have h1 := fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point
  have one : t 1 = 1 := by
    rw [fusionFPDim_sum_simples,← Equiv.sum_comp (L)] at d
    change ∑ i : Fin 5, (t i : ℝ) * fusionFPDim ℂ ((L) i).rep = 2 at d
    simp only [Fin.sum_univ_five,u,h0,h1,z 2 (by decide) (by decide),
      z 3 (by decide) (by decide),z 4 (by decide) (by decide)] at d
    have q : (t 1 : ℝ) = 1 := by push_cast at d; linarith
    exact_mod_cast q
  let := AdmitsFusion.ofExisting ℂ C
  let := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  apply nonempty_iso_of_finrank_hom_eq (C := C) ℂ
  intro i
  obtain ⟨j,rfl⟩ := (L).surjective i
  rw [finrank_hom_biprod,← (Linear.homCongr ℂ (Iso.refl ((L) j).rep) eu).finrank_eq,
    simpleClass_hom_finrank,simpleClass_hom_finrank]
  change t j = _
  fin_cases j <;> simp [u,one,z]

omit [Fintype (SimpleClass C)] in
theorem swap_dimension : fusionFPDim ℂ W = fusionFPDim ℂ Y := by
  rw [← fusionFPDim_iso ℂ m.swap.some,fusionFPDim_tensor,
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point,one_mul]

omit [Fintype (SimpleClass C)] in
theorem total :
    fusionGlobalFPDim (C := C) ℂ =
      2 + fusionFPDim ℂ X ^ 2 + 2 * fusionFPDim ℂ Y ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (L), Fin.sum_univ_five,
    fusionFPDim_rep_of_invertible ℂ ((L) 0) ((m.inv 0).mpr (by decide)),
    fusionFPDim_rep_of_invertible ℂ ((L) 1) m.point,m.swap_dimension]
  ring

variable {A : C} [MonObj A] (et : IsConnectedEtaleAlgebraObject ℂ A)
    (iso : A ≅ (𝟙_ C) ⊞ (m.label 1).rep)
local notation "F" => (rightModuleMonad A).free
local notation "R" => (rightModuleMonad A).forget

private def tensorIso (i : Fin 5) (j : Fin 5) (h : g ⊗ ((L) i).rep ≅ ((L) j).rep) :
    ((L) i).rep ⊗ A ≅ ((L) i).rep ⊞ ((L) j).rep :=
  (tensorLeft ((L) i).rep).mapIso iso ≪≫
    (tensorLeft ((L) i).rep).mapBiprod (𝟙_ C) g ≪≫
    biprod.mapIso (ρ_ _) (β_ _ g ≪≫ h)

include et iso in
omit [Fintype (SimpleClass C)] in
theorem moving_simple : Simple ((F).obj Y) := by
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let := AdmitsFusion.ofExisting ℂ (RightModules A)
  let := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := RightModules A)
  apply simple_of_finrank_end_eq_one ℂ
  rw [← (LinearAdjunction.homEquiv ℂ (rightModuleMonad A).adj Y ((F).obj Y)).finrank_eq]
  change Module.finrank ℂ (Y ⟶ Y ⊗ A) = 1
  rw [(Linear.homCongr ℂ (Iso.refl Y) (m.tensorIso iso 3 4 m.swap.some)).finrank_eq,
    finrank_hom_biprod, simpleClass_hom_finrank, simpleClass_hom_finrank]
  simp

include et iso in
omit [Fintype (SimpleClass C)] in
theorem fixed_split :
    ∃ i j : SimpleClass (RightModules A), i ≠ j ∧ Nonempty ((R).obj i.rep ≅ X) ∧
      Nonempty ((R).obj j.rep ≅ X) := by
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  refine ModularHeight.split_two (R) X ((F).obj X) (m.tensorIso iso 2 2 m.fixed.some) ?_
  exact fun N => (LinearAdjunction.homEquiv ℂ (rightModuleMonad A).adj X N).finrank_eq.symm

omit [Fintype (SimpleClass C)] in
theorem moving_large : 1 < fusionFPDim ℂ Y := by
  have h := one_le_fusionFPDim_sq ℂ ((L) 3)
  have ne : fusionFPDim ℂ Y ^ 2 ≠ 1 := by
    intro e
    exact (show ¬ ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide)
      ((m.inv 3).mp (tensorInvertible_of_fusionFPDim_sq ℂ _ e))
  nlinarith [lt_of_le_of_ne h ne.symm,fusionFPDim_rep_pos ℂ ((L) 3)]

include et in
omit [Fintype (SimpleClass C)] in
private theorem disjoint {i : SimpleClass (RightModules A)}
    (u : (R).obj i.rep ≅ X) :
    ¬ Nonempty ((R).obj i.rep ≅ A) ∧ ¬ Nonempty ((R).obj i.rep ≅ Y ⊞ W) := by
  constructor
  · rintro ⟨h⟩
    have k : Module.finrank ℂ (((L) 0).rep ⟶ X) = 1 := by
      rw [(Linear.homCongr ℂ (Iso.refl _) (u.symm ≪≫ h)).finrank_eq,
        m.unit,(Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq]
      exact et.2
    simp [simpleClass_hom_finrank] at k
  · rintro ⟨h⟩
    have k : Module.finrank ℂ (X ⟶ X) = Module.finrank ℂ (X ⟶ Y ⊞ W) :=
      (Linear.homCongr ℂ (Iso.refl _) (u.symm ≪≫ h)).finrank_eq
    simp [finrank_hom_biprod,simpleClass_hom_finrank] at k

include et iso in
omit [Fintype (SimpleClass C)] in
/-- The four quotient simples, with their dimensions in terms of the
two noninvertible orbits upstairs. -/
theorem quotient_labels (dim : fusionFPDim ℂ A = 2) :
    letI := RightModules.fusion ℂ A et
    ∃ e : Fin 4 ≃ SimpleClass (RightModules A), e 0 = fusionUnitClass ℂ ∧
      fusionFPDim ℂ (e 1).rep = fusionFPDim ℂ X / 2 ∧
      fusionFPDim ℂ (e 2).rep = fusionFPDim ℂ X / 2 ∧
      fusionFPDim ℂ (e 3).rep = fusionFPDim ℂ Y := by
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let := SimpleClass.fintype ℂ (RightModules A)
  obtain ⟨i,j,ne,⟨u⟩,⟨v⟩⟩ := m.fixed_split et iso
  let := m.moving_simple et iso
  let y := SimpleClass.of ((F).obj Y)
  let o := fusionUnitClass (C := RightModules A) ℂ
  have p (i : SimpleClass (RightModules A)) (u : (R).obj i.rep ≅ X) :
      fusionFPDim ℂ i.rep = fusionFPDim ℂ X / 2 := by
    apply (eq_div_iff (two_ne_zero : (2:ℝ) ≠ 0)).mpr
    rw [← fusionFPDim_iso ℂ u]
    change _ = fusionFPDim ℂ i.rep.A
    rw [RightModules.fpDim_carrier ℂ A et,dim,mul_comm]
  have q : fusionFPDim ℂ y.rep = fusionFPDim ℂ Y := by
    rw [show y = _ from rfl, fusionFPDim_iso ℂ (SimpleClass.repOfIso ((F).obj Y))]
    exact fusionFPDim_map ℂ (F) (RightModules.freeTensoratorIso A)
      (RightModules.freeTensorUnitIso A) _
  have t : fusionFPDim ℂ o.rep = 1 := by
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  have yo : y ≠ o := by
    intro h
    rw [h,t] at q
    exact m.moving_large.ne q
  have dis (a : SimpleClass (RightModules A)) (w : (R).obj a.rep ≅ X) :
      a ≠ o ∧ a ≠ y := by
    obtain ⟨d,e⟩ := m.disjoint et w
    constructor
    · rintro rfl
      exact d ⟨(R).mapIso (fusionUnitClassRepIso ℂ)⟩
    · rintro rfl
      exact e ⟨(R).mapIso (SimpleClass.repOfIso _) ≪≫ m.tensorIso iso 3 4 m.swap.some⟩
  have hi := dis _ u
  have hj := dis _ v
  let f : Fin 4 → SimpleClass (RightModules A) := ![o,i,j,y]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [f] at h ⊢ <;> grind only
  let w (a : SimpleClass (RightModules A)) := fusionFPDim ℂ a.rep ^ 2
  have sum : ∑ a, w (f a) = ∑ b, w b := by
    change _ = ∑ b : SimpleClass (RightModules A), fusionFPDim ℂ b.rep ^ 2
    rw [← fusionGlobalFPDim_eq_sum,RightModules.globalFPDim ℂ A et,dim,m.total]
    rw [Fin.sum_univ_four]
    change fusionFPDim ℂ o.rep ^ 2 + fusionFPDim ℂ i.rep ^ 2 +
      fusionFPDim ℂ j.rep ^ 2 + fusionFPDim ℂ y.rep ^ 2 = _
    rw [t,p _ u,p _ v,q]
    ring
  have surj : Function.Surjective f := by
    intro b
    by_contra miss
    have outside : b ∉ Finset.univ.image f := by simpa using miss
    have lt := Finset.sum_lt_sum_of_subset (f := w) (Finset.subset_univ (Finset.univ.image f))
      (Finset.mem_univ b) outside (sq_pos_of_pos (fusionFPDim_rep_pos ℂ b))
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image (fun _ _ _ _ h => inj h),sum] at lt
    exact lt_irrefl _ lt
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,rfl,p _ u,p _ v,q⟩

end CatLib.RankFive.MixedInvolution
