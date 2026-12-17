/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:30:02 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairFlatten
public import CatLib.FusionCategory.Witt.GluingDiagonal

/-! # Matching branches across a braid-reversing equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter Witt.Product
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3600
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]

/-- In the positive pointed case, the self-crossing of the dual in
the reverse category is the reciprocal of the original twist. -/
theorem reverse_dual_self {r : RibbonStructure C} (hr : PositiveRibbon r)
    (pt : IsPointedTensorCategory (C := C)) (i : SimpleClass C) {a : ℂ}
    (hi : r.θ.hom.app i.rep = a⁻¹ • 𝟙 i.rep) (nz : a ≠ 0) :
    letI := reverseBraiding C
    let V := (fusionDualClass ℂ i).rep
    (β_ V V).hom = a • 𝟙 _ := by
  let j := fusionDualClass ℂ i
  let := simple_rightDual ℂ i.rep
  let e : j.rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  have hd : r.θ.hom.app (i.repᘁ : C) = a⁻¹ • 𝟙 (i.repᘁ : C) := by
    rw [← r.ribbon, hi]
    have h : rightAdjointMate (a⁻¹ • 𝟙 i.rep) = a⁻¹ • rightAdjointMate (𝟙 i.rep) := by
      simp [rightAdjointMate]
    rw [h, rightAdjointMate_id]
  have h : twistScalar ℂ r j = a⁻¹ := smul_left_injective ℂ (id_nonzero j.rep)
    ((twistScalar_smul_id ℂ r j).trans (twist_iso e hd))
  change (β_ j.rep j.rep).inv = a • 𝟙 _
  apply (cancel_epi (β_ j.rep j.rep).hom).mp
  rw [Iso.hom_inv_id, hr.self_braiding_eq_twist j
      (fusionFPDim_rep_of_invertible ℂ j (pt _ inferInstance)), h,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, inv_smul_smul₀ nz]

end

section
variable {X : Witt.Model ℂ} {W : Fin 4 → X.C} (T : IsingRows X W)
    (N : ℕ) [NeZero N]
open CyclicMetric
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] CyclicMetric.braidedFusion commutative localFusion

theorem cyclic_twist (i : Fin 4) :
    (ribbon N).θ.hom.app (numbering N i).rep.obj.A =
      (fourTwist i)⁻¹ • 𝟙 (numbering N i).rep.obj.A := by
  apply twist_iso (underlyingIso N i)
  let U := LocalModules.forget Rg
  have t := congrArg U.map (twist_branch N i.val)
  erw [U.map_smul, U.map_id] at t
  have h : ((Ising.ζ ^ 2)⁻¹ ^ (i.val*i.val)) = (fourTwist i)⁻¹ := by
    rw [inv_pow]
    congr 1
    fin_cases i
    · exact pow_zero _
    · exact pow_one _
    · exact fourth_twist
    · change (Ising.ζ ^ 2) ^ 9 = Ising.ζ ^ 2
      rw [show 9 = 4+4+1 from rfl, pow_succ, pow_add, fourth_twist]
      ring
  rw [h] at t
  exact t

theorem local_cyclic_twist (i : Fin 4) :
    (LocalModules.ribbon ℂ Rg (connected N) (ribbon N)
      ((positive N).twist_eq_id (connected N))).θ.hom.app (numbering N i).rep =
      (fourTwist i)⁻¹ • 𝟙 (numbering N i).rep := by
  apply (LocalModules.forget Rg).map_injective
  rw [Functor.map_smul]
  exact cyclic_twist N i

theorem four_nonzero (i : Fin 4) : fourTwist i ≠ 0 := by
  have nz : Ising.ζ ≠ 0 := Complex.exp_ne_zero _
  fin_cases i <;> simp [fourTwist,nz]

section
variable {Y : Witt.Model ℂ}
    (R : Y.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
    (E : LocalDualEquivalence T.H.X T.hH R hR)

include T E in
/-- A matching of local categories supplies the negative cyclic model on the right. -/
theorem IsingRows.right_equivalence :
    letI := LocalModules.braidedFusion ℂ R hR
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules R) (CyclicMetric.Ambient 1)) := by
  obtain ⟨L⟩ := T.equivalent
  let := LocalModules.braidedFusion ℂ R hR
  let := LocalModules.braidedFusion ℂ T.H.X T.hH
  let := reverseBraiding (LocalModules R)
  let E' := E.reverse
  let := reverseBraiding (LocalModules R)
  let := reverseBraiding (LocalModules T.H.X)
  exact ⟨E'.trans L⟩

theorem IsingRows.partner_transfer (u : Fin 4 ≃ SimpleClass (LocalModules R)) (i : Fin 4)
    {r : RibbonStructure Y.C} (hr : PositiveRibbon r) :
    letI := LocalModules.braidedFusion ℂ R hR
    letI := (LocalModules.braidedFusion ℂ R hR).rigid
    IsPointedTensorCategory (C := LocalModules R) →
    (LocalModules.ribbon ℂ R hR r (hr.twist_eq_id hR)).θ.hom.app (u i).rep =
      (fourTwist i)⁻¹ • 𝟙 (u i).rep →
    ∃ j : Fin 4, fourTwist j = fourTwist i ∧
      Nonempty ((dualPartner T.H.X T.hH R hR u E i).obj.A ≅ W j) := by
  intro pt tw
  let := LocalModules.braidedFusion ℂ T.H.X T.hH
  let := (LocalModules.braidedFusion ℂ T.H.X T.hH).rigid
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  let V := (fusionDualClass ℂ (u i)).rep
  have t := reverse_dual_self (LocalModules.positiveRibbon R hR hr)
    pt (u i) tw (four_nonzero i)
  have v : IsTensorInvertible V := pt _ inferInstance
  let M := dualPartner T.H.X T.hH R hR u E i
  have mi : IsTensorInvertible M := by
    let := reverseBraiding (LocalModules R)
    exact v.map E.equiv.functor
  let := FusionCategory.simpleUnit (C := LocalModules T.H.X) ℂ
  let := mi.simple
  let := (mi.tensor mi).simple
  obtain ⟨j,hj⟩ := T.e.surjective (SimpleClass.of M)
  let e : M ≅ (T.e j).rep :=
    (SimpleClass.repOfIso M).symm ≪≫ eqToIso (congrArg SimpleClass.rep hj.symm)
  refine ⟨j,?_,⟨(LocalModules.forget T.H.X).mapIso e ≪≫ (T.rows j).some⟩⟩
  have h : (β_ M M).hom = fourTwist i • 𝟙 _ := by
    let := reverseBraiding (LocalModules R)
    let := BraidedFusionCategory.ofExisting ℂ (LocalModules R)
    exact self_map E t
  exact smul_left_injective ℂ (id_nonzero (M ⊗ M))
    ((self_iso e (T.crossing j)).symm.trans h)

end

abbrev IsingRows.duality := LocalDualEquivalence (Y := model N) T.H.X T.hH Rg (connected N)

/-- Compose the two metric identifications with the same explicit cyclic category. -/
theorem IsingRows.duality_exists : Nonempty (T.duality N) := by
  obtain ⟨L⟩ := T.equivalent
  obtain ⟨B⟩ := local_equivalence N
  let := LocalModules.braidedFusion ℂ T.H.X T.hH
  let := reverseBraiding (LocalModules T.H.X)
  let F := B.trans L.symm
  exact ⟨F.reverse⟩

abbrev IsingRows.partner (E : T.duality N) (i : Fin 4) :=
  dualPartner (Y := model N) T.H.X T.hH Rg (connected N) (numbering N) E i

/-- A braid-reversing equivalence may exchange the two odd lines. Their
ambient rows are identical, and the two even lines are distinguished by
their self-crossings. -/
theorem IsingRows.partner_iso (E : T.duality N) (i : Fin 4) :
    ∃ j : Fin 4, fourTwist j = fourTwist i ∧ Nonempty ((T.partner N E i).obj.A ≅ W j) := by
  exact T.partner_transfer (Y := model N) Rg (connected N) E (numbering N) i (positive N)
    (pointed_local N) (local_cyclic_twist N i)

end

end CatLib.ModularHeight
