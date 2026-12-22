/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:38:21 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.SpinDual
public import CatLib.FusionCategory.PrimeDegrees.ExceptionalCenter

/-! # Super-modular fusion categories of global dimension eight -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "γ" => fusionUniversalGrading ℂ C
local notation "T" => invertibles ℂ C
variable {r : RibbonStructure C} (B : Fermionic.Sector r)

include B in
theorem spin_factor (val : fusionGlobalFPDim (C := C) ℂ = 8)
    (h : HasGeneralizedTambaraYamagamiRules C) (i : L)
    (ni : ¬ IsTensorInvertible i.rep) (d : fusionFPDim ℂ i.rep ^ 2 = 2) :
    ∃ S : ClosedSimpleClasses ℂ C, S.fpDim = 4 ∧ IsMugerNondegenerate S.Category ∧
      S.centralizer = (⊤ : ClosedSimpleClasses ℂ C).centralizer ∧ S.mem i := by
  obtain ⟨S,mem⟩ := spin_subcategory h i ni (spin_dual B val h i d)
  have spin := (mem i).mpr (.inr rfl)
  have out : ¬ S.mem B.f := by
    intro hin
    rcases (mem B.f).mp hin with he|he
    · obtain ⟨e⟩ := ((h.degree_one_iff_stabilizer ℂ ni B.f).mp he).2
      apply B.free i
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨B.rep i ≪≫ e⟩
    exact ni (he ▸ B.fermion.invertible)
  let Z := (⊤ : ClosedSimpleClasses ℂ C).centralizer
  have size : S.fpDim = 4 := by
    have e : Finset.univ.filter S.mem =
        insert i (Finset.univ.filter (γ).neutralClasses.mem) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem]
      exact or_comm
    have n : i ∉ Finset.univ.filter (γ).neutralClasses.mem :=
      fun w => ni (h.invertible_of_neutral ℂ (Finset.mem_filter.mp w).2)
    rw [fpDim_eq_sum,e,Finset.sum_insert n,← fpDim_eq_sum,← h.fpDim_sq_eq_neutral ℂ ni,d]
    norm_num
  have join : S ⊔ Z = ⊤ := by
    by_contra ne
    have le := (S ⊔ Z).two_le_fpIndex ne
    rw [fpIndex,val,le_div_iff₀ (S ⊔ Z).fpDim_pos] at le
    have gt : S < S ⊔ Z := by
      refine lt_of_le_of_ne le_sup_left fun eq => out ?_
      have z : Z.mem B.f := fun X _ => B.central X
      exact (sup_eq_left.mp eq.symm) z
    linarith [strictMono_fpDim gt]
  have cent : S.centralizer = Z := by
    have z := S.centralizer_sup_mugerCenter
    rw [show S ⊔ (⊤ : ClosedSimpleClasses ℂ C).centralizer = ⊤ from join] at z
    exact z.symm
  refine ⟨S,size,S.nondegenerate_iff_inf_centralizer.mpr ?_,cent,spin⟩
  rw [cent]
  refine le_antisymm (fun j hj => ?_) (trivial_le _)
  have tr := (B.center j).mp fun X => hj.2 X (by rw [property_top]; trivial)
  exact tr.resolve_right (fun he => out (he ▸ hj.1))

variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (8:ℂ))
include hs dim


/-- Yu, Lemma 4.4. The nondegenerate complement of the odd line is
either pointed or an Ising category, as detected by dimension four. -/
theorem super_eight (s : SuperCenter ℂ C) :
    ∃ S : ClosedSimpleClasses ℂ C,
      letI := BraidedFusionCategory.ofExisting ℂ S.Category
      S.fpDim = 4 ∧ IsMugerNondegenerate S.Category ∧
      Nonempty (LinearBraidedEquivalence ℂ (FusionProduct ℂ (SVec ℂ) S.Category) C) := by
  have val := fp_eight P hs dim
  by_cases pt : IsPointedTensorCategory (C := C)
  · obtain ⟨S,nd,_,⟨E⟩⟩ := s.exists_pointed_factorization pt
    let := BraidedFusionCategory.ofExisting ℂ S.Category
    refine ⟨S,?_,nd,⟨E⟩⟩
    have e := fusionGlobalFPDim_equivalence ℂ E.equiv
    rw [val,fusionProduct_globalFPDim,SVec.globalFPDim] at e
    change 2 * S.fpDim = 8 at e
    linarith
  obtain ⟨i,ni⟩ : ∃ i : L, ¬ IsTensorInvertible i.rep := by
    by_contra! h
    exact pt fun X _ => (h (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
  have nint : ¬ IsIntegralFusion (C := C) ℂ := by
    intro int
    obtain ⟨m,hm⟩ := int i.rep
    have ne : fusionFPDim ℂ i.rep ≠ 1 :=
      fun e => ni (tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [e,one_pow]))
    have lt := PrimeDegrees.pair_bound s i ne
    rw [val] at lt
    have ml : 0 < (m : ℝ) := hm ▸ fusionFPDim_rep_pos ℂ i
    have lo : 0 < m := by exact_mod_cast ml
    have mn : m ≠ 1 := by intro e; apply ne; rw [hm,e,Int.cast_one]
    have hi : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [hm] at lt
    nlinarith
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (eight P hs dim))
  obtain ⟨S,size,nd,cent,_⟩ := spin_factor (Fermionic.ofSuperCenter s ht) val
    (eight_rules P hs dim nint) i ni (nonintegral_eight P hs dim nint i ni)
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  have test (W : C) : s.F.essImage W ↔ ∀ X : S.Category, Centralizes X.obj W := by
    rw [s.transparent]
    have eq := congrArg (fun A : ClosedSimpleClasses ℂ C => A.property W) cent
    rw [centralizer,centralizer,centralizerClasses_property,centralizerClasses_property,
      property_top] at eq
    constructor
    · exact fun h X => (h X.obj).symm
    intro h Y
    have m : braidedCentralizer S.property W := fun V v => (h ⟨V,v⟩).symm
    exact (eq.mp m) Y trivial
  exact ⟨S,size,nd,⟨(braidedSwap ℂ (SVec ℂ) S.Category).trans
    (FusionImage.braidedEquivalence ℂ S.property.ι s.F S.property.fullyFaithfulι s.ff test nd)⟩⟩

end CatLib.SmallGlobal
