/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:02:16 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.PointedCover
public import CatLib.Classification.RankFour.RepA4.Reduction
public import CatLib.FusionCategory.Grading.PointedRadical
import CatLib.FusionCategory.Grading.SimpleStabilizer
import CatLib.FusionCategory.Symmetric.OddDimension

/-! # The three central lines form a Tannakian subcategory

Tensoring by a central line permutes the three lines in the common
restriction row. Its uniqueness shows that all central lines stabilize
one simple object. In particular they are adjoint, so they centralize
one another. Odd order now gives a genuine Tannakian symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
open ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory

namespace Gram

include h in
theorem support_lines {a : L} (v : entry e a 0 = 1) (g : entry e a 2 = 1)
    (j : entry e a 3 = 1) (Y : C) (hy : IsTensorInvertible Y) :
    0 < Module.finrank ℂ (Y ⟶ a.rep.1) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := hy.simple
  let y := SimpleClass.of Y
  have ny := (invertible_iff h y).mp (hy.of_iso (SimpleClass.repOfIso Y).symm)
  have pos : 0 < FusionCenter.Restriction.coeff a y := by
    obtain ⟨i,eq⟩ := e.surjective y
    rw [← eq] at ny ⊢
    fin_cases i
    · exact Nat.zero_lt_one.trans_eq v.symm
    · exact False.elim (ny rfl)
    · exact Nat.zero_lt_one.trans_eq g.symm
    · exact Nat.zero_lt_one.trans_eq j.symm
  exact pos.trans_eq (Linear.homCongr ℂ (SimpleClass.repOfIso Y) (Iso.refl _)).finrank_eq

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
include h

theorem stabilizer : ∃ a : L, ∀ i : L, IsTensorInvertible i.rep →
    Nonempty (i.rep ⊗ a.rep ≅ a.rep) := by
  obtain ⟨a,v,g,j⟩ := common_row h
  refine ⟨a,fun i hi => ?_⟩
  let := hi.isEquivalence_tensorLeft
  let : Simple (i.rep ⊗ a.rep) := simple_obj (tensorLeft i.rep) a.rep
  let b := SimpleClass.of (i.rep ⊗ a.rep)
  let iso : b.rep.1 ≅ (i.rep.1 ⊗ a.rep.1) :=
    (Center.forget C).mapIso (SimpleClass.repOfIso _)
  have inv : IsTensorInvertible i.rep.1 := hi.map (Center.forget C)
  have occ (n : Fin 4) (ne : n ≠ 1) : entry e b n ≠ 0 := by
    have q := ((inv.dual (i.rep.1ᘁ : C)).tensor ((invertible_iff h (e n)).mpr
      (e.injective.ne ne)))
    have p := support_lines h v g j _ q
    let adj := tensorLeftAdjunction i.rep.1 (i.rep.1ᘁ : C)
    change Module.finrank ℂ ((e n).rep ⟶ b.rep.1) ≠ 0
    rw [(Linear.homCongr ℂ (Iso.refl _) iso).finrank_eq]
    exact (p.trans_eq (adjointHomLinearEquiv ℂ adj (e n).rep a.rep.1).finrank_eq.symm).ne'
  have eq := row_unique h v g (occ 0 (by decide)) (occ 2 (by decide))
  exact ⟨(SimpleClass.repOfIso _).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq)⟩

end Gram

set_option quotPrecheck false
local notation "P" => invertibles ℂ (Center C)
variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
include h

omit h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem symmetric_of_stabilizer {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    [Fintype (SimpleClass D)] (a : SimpleClass D)
    (fix : ∀ i : SimpleClass D, IsTensorInvertible i.rep → Nonempty (i.rep ⊗ a.rep ≅ a.rep)) :
    invertibles ℂ D ≤ (invertibles ℂ D).centralizer := by
  refine le_trans ?_ (adjoint_le_pointed_centralizer (k := ℂ) (C := D))
  intro i hi
  have inv : IsTensorInvertible i.rep := hi
  have occur := (invertible_occurs_dual_iff ℂ inv a).mpr (fix i inv)
  obtain ⟨f,hf⟩ := (fusion_coeff_dual_ne_zero_iff ℂ a i).mp occur
  have gen : (⊤ : ClosedSimpleClasses ℂ D).adjoint.property (a.rep ⊗ a.repᘁ) := by
    rw [property_adjoint,property_top]
    exact fun _ _ _ inc => inc _ ⟨a.rep,trivial,inferInstance,⟨Iso.refl _⟩⟩
  exact gen i ⟨f,hf⟩

theorem central_pointed_symmetric : (P) ≤ (P).centralizer := by
  obtain ⟨a,fix⟩ := Gram.stabilizer h
  exact symmetric_of_stabilizer a fix

theorem central_pointed_tannakian : (P).Tannakian := by
  let := (P).inheritedSymmetry (central_pointed_symmetric h)
  apply ((P).tannakian_iff (central_pointed_symmetric h)).mpr
  apply isTannakian_of_odd_fpDim (n := 3) _ (by decide)
  exact (central_pointed_mass h).trans (by norm_num)

end CatLib.RankFour.RepA4
