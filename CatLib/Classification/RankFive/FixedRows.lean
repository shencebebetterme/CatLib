/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:52:24 +08:00
-/
module

public import CatLib.Classification.RankFive.FixedColumns
public import CatLib.Classification.RankFive.Characters
public import CatLib.FusionCategory.Codegree.PointedRows
import CatLib.FusionCategory.Codegree.CharacterMoments
public import CatLib.FusionCategory.Center.GaloisModularRows

/-! # Restricting the induced unit when all noninvertibles are fixed

Every non-Perron row with trivial restriction to the group sees each
invertible once. A row supported on the group sees no other invertible
than the unit. This follows by counting characters and overlaps.

See S. Palcoux, hexagon 2611.00986v3, §7.1, p. 14.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Fixed
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ
open FusionCenter FusionCenter.Restriction InducedUnit CharacterProjector Codegree
open GrothendieckRing Finset
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500

local notation "L" => SimpleClass (Center C)
local notation "A" => inducedUnitSupport (C := C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => fusionGlobalFPDim (C := C) ℂ
set_option quotPrecheck false
local notation "S" => Finset.univ.filter (invertibles ℂ C).mem

variable {p : ℕ} (order : Nat.card (Skeleton C)ˣ = p)
    (fix : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → invertibles ℂ C ≤ leftStabilizer ℂ i.rep)
    [Fintype (SimpleClass (Center C))] (π : PivotalStructure C)
    (hs : π.IsSpherical) (hp : ∀ i : SimpleClass C,
      pivotalDimension ℂ π i.rep = (fusionFPDim ℂ i.rep : ℂ))

include rank π

private theorem perron_zero (b : L) (hb : b ∈ A)
    (dim : fusionFPDim ℂ b.rep.1 = 1) (g : I) (ne : g ≠ u) : coeff b g = 0 := by
  let m (i : I) := (coeff b i : ℝ) * fusionFPDim ℂ i.rep
  have z : m u = 1 := by
    change (vacuum b : ℝ) * _ = _
    rw [vacuum_entry rank π b,ite_eq_left hb,
      fusionFPDim_rep_of_invertible ℂ _ (P).unit,Nat.cast_one,one_mul]
  have s : ∑ i, m i = 1 := (fusionFPDim_sum_simples ℂ _).symm.trans dim
  have e : ∑ i ∈ univ.erase u, m i = 0 := by
    rw [← add_sum_erase _ _ (mem_univ u),z] at s
    exact add_left_cancel (s.trans (add_zero _).symm)
  by_contra nz
  exact (ne_of_gt (sum_pos'
    (s := univ.erase u) (f := m)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ j).le)
    ⟨g,mem_erase.mpr ⟨ne,mem_univ _⟩,mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))
      (fusionFPDim_rep_pos ℂ g)⟩)) e

include order fix hs hp in
theorem nonidentity_columns (small : p = 2 ∨ p = 3) (x : I) (nx : ¬ IsTensorInvertible x.rep)
    (χ : I ≃ R) (a : I ≃ ↥(A))
    (dim : ∀ i, (fusionFPDim ℂ (a i).val.rep.1 : ℂ) = (D : ℂ) / dualCodegree (χ i))
    (g : I) (inv : IsTensorInvertible g.rep) (ne : g ≠ u) (i : I) :
    coeff (a i).val g = if χ i = d ∨ PointedRow (χ i) then 0 else 1 := by
  have card : (S).card = p := by
    rw [← Fintype.card_subtype,pointed_order,order]
  have sv := card_pointedRows fix x nx χ χ.injective
  rw [card] at sv
  let t := χ.symm d
  have pd : ¬ PointedRow d := fun h =>
    (Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ x).ne')
      (by simpa using h x nx)
  let e (j : I) : ℕ := if χ j = d ∨ PointedRow (χ j) then 0 else 1
  have count : ∑ j, e j = 5-p := by
    let E := univ.filter fun j => PointedRow (χ j)
    have h : t ∉ E := by simp [t,E,pd]
    have zero (j : I) : e j = if j ∈ (insert t E)ᶜ then 1 else 0 := by
      simp [e,E,t,Equiv.eq_symm_apply]
      split_ifs <;> tauto
    simp_rw [zero]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,
      card_compl,card_insert_of_notMem h,rank]
    exact congrArg (5 - ·) sv
  let m (j : I) := coeff (a j).val g
  have total : ∑ j, m j = 5-p := by
    change ∑ j, (fun b : ↥(A) => coeff b.val g) (a j) = _
    refine (a.sum_comp (fun b => coeff b.val g)).trans ((sum_coe_sort _ (fun b => coeff b g)).trans ?_)
    exact overlap rank order fix π g inv ne
  have le (j : I) (_ : j ∈ univ) : m j ≤ e j := by
    have bound := multiplicity rank order fix π hs hp small g inv ne (a j).val (a j).property
    unfold m e
    split_ifs with hj
    · apply Nat.le_zero.mpr
      rcases hj with h|h
      · apply perron_zero rank π _ (a j).property _ g ne
        have s := dim j
        rw [h,Frobenius.Tower.OrbitDegree.fp_codegree,
          div_self (Complex.ofReal_ne_zero.mpr fusionGlobalFPDim_pos.ne')] at s
        exact_mod_cast s
      · apply bound.2
        have s := dim j
        rw [h.codegree,card,eq_div_iff (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)),mul_comm] at s
        rw [show restrictedDimension (fun k : I => fusionFPDim ℂ k.rep) (a j).val =
          fusionFPDim ℂ (a j).val.rep.1 from (fusionFPDim_sum_simples ℂ _).symm]
        exact_mod_cast s
    · exact bound.1
  exact (sum_eq_sum_iff_of_le le).mp (total.trans count.symm) i (mem_univ _)

omit rank π [Fintype L] in
private theorem pointed_vanish {ψ : R} (h : PointedRow ψ)
    (x : I) (nx : ¬ IsTensorInvertible x.rep)
    (Y : C) (hy : ∀ g : I, IsTensorInvertible g.rep → Module.finrank ℂ (g.rep ⟶ Y) = 1) :
    ψ (of Y) = 0 := by
  rw [of_eq_sum_simples ℂ Y,map_sum]
  apply Eq.trans _ (h.sum_zero x nx)
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : (P).mem i
  · simp [hy i hi,hi]
  · simp [hi,h i hi]

include order fix hs hp in
theorem pointed_multiplicity (small : p = 2 ∨ p = 3) (x : I) (nx : ¬ IsTensorInvertible x.rep)
    (χ : I ≃ R) (a : I ≃ ↥(A))
    (dim : ∀ i, (fusionFPDim ℂ (a i).val.rep.1 : ℂ) = (D : ℂ) / dualCodegree (χ i))
    (transfer : ∀ i, HasTransferCharacter π (a i).val.rep (χ i))
    (k : I) (pointed : PointedRow (χ k)) :
    fusionFPDim ℂ x.rep = (p : ℝ) * coeff (a k).val x := by
  let B (j : I) := (a j).val.rep.1
  let t := χ.symm d
  have ht : χ t = d := χ.apply_symm_apply _
  have vanish (i : I) (nt : i ≠ t) (ordinary : ¬ PointedRow (χ i)) : χ i (of (B k)) = 0 := by
    have v : χ k (of (B i)) = 0 := by
      apply pointed_vanish pointed x nx
      intro g inv
      by_cases unit : g = u
      · subst g
        change vacuum (a i).val = 1
        rw [vacuum_entry rank π,ite_eq_left (a i).property]
      change coeff (a i).val g = 1
      rw [nonidentity_columns rank order fix π hs hp small x nx χ a dim g inv unit,
        ite_eq_right (not_or.mpr ⟨fun w => nt (χ.injective (w.trans ht.symm)),ordinary⟩)]
    let r := ribbonCenterOfSpherical ℂ π hs
    have ht' : CenterTwistInducedBy π r.toBraidingTwist := centerBraidingTwist_induced π
    have eq := RibbonStructure.sMatrix_comm ℂ r (a i).val (a k).val
    rw [sMatrix_eq_transfer_character π r ht' (transfer i),
      sMatrix_eq_transfer_character π r ht' (transfer k),v,zero_mul,
      π.fpDim_of_simples hp,dim i] at eq
    have nd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fusionGlobalFPDim_pos.ne'
    have nf : dualCodegree (χ i) ≠ 0 := fun z => (dualCodegree_positive _).ne' (congrArg Complex.re z)
    exact (mul_eq_zero.mp eq).resolve_right (div_ne_zero nd nf)
  have exp := full_object χ χ.injective rfl (B k) x.rep
  simp_rw [← character_dual_object] at exp
  rw [sum_eq_single_of_mem t (mem_univ _)] at exp
  · have pd : dualCodegree (χ k) = p := by
      rw [pointed.codegree,← Fintype.card_subtype,pointed_order,order]
    rw [ht,Frobenius.Tower.OrbitDegree.fp_codegree,RingHom.comp_apply,RingHom.comp_apply,
      fusionFPCharacter_of,fusionFPCharacter_of,fusionFPDim_dual_rep] at exp
    change (fusionFPDim ℂ (a k).val.rep.1 : ℂ) * (fusionFPDim ℂ x.rep : ℂ) / (D : ℂ) =
      (coeff (a k).val x : ℂ) at exp
    rw [dim,pd] at exp
    have nd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fusionGlobalFPDim_pos.ne'
    have np : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp at exp
    exact_mod_cast exp
  · intro i _ nt
    by_cases pi : PointedRow (χ i)
    · rw [character_dual_eq_conjugate,pi x nx,map_zero,mul_zero,zero_div]
    · rw [vanish i nt pi,zero_mul,zero_div]

end CatLib.RankFive.Fixed
