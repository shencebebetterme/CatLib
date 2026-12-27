/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:47:16 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.IsingMarking
public import CatLib.FusionCategory.Grading.HallDeequivariantization
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.FusionCategory.SuperWitt.CenterTransfer
public import CatLib.FusionCategory.SuperWitt.OddLineAction
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-!
# Nondegeneracy of braided Ising categories

The transparent subcategory is integral, hence pointed. It cannot have
dimension two. In the super case the odd line would fix the spin, while
in the Tannakian case de-equivariantization would force integrality.

The statement follows quantum-topology 4934c65, R0765, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory ClosedSimpleClasses Deequivariantization
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]
local notation "P" => invertibles k C
local notation "Z" => centralizerClasses k (⊤ : ObjectProperty C)
local notation "γ" => fusionUniversalGrading k C

private theorem integral_of_tannakian_center_two [Fintype (SimpleClass C)]
    (dim : fusionGlobalFPDim (C := C) k = 4) (two : (Z).fpDim = 2)
    (t : IsTannakian k (Z).Category) : IsIntegralFusion (C := C) k := by
  let := SymmetricFusionCategory.ofExisting k (Z).Category
  obtain ⟨G,_,_,⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k (Z).Category).mp t
  let := Fintype.ofFinite G
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  have order : (Nat.card G : ℝ) = 2 :=
    ((fusionGlobalFPDim_equivalence k e.equiv).trans
      (FiniteGroupRepresentations.globalFPDim k G)).symm.trans two
  let F := e.symm.equiv.functor ⋙ (Z).property.ι
  have ctr (V : FDRep k G) (X : C) : Centralizes X (F.obj V) := by
    have h : (Z).property (F.obj V) := (e.symm.equiv.functor.obj V).property
    rw [centralizerClasses_property] at h
    exact (h X trivial).symm
  let := braidedFusion F ctr
  have d := dim_modules F ctr
  rw [dim, order] at d
  let := SimpleClass.fintype k (Modules F)
  have pt := pointed_of_prime_globalFPDim_of_charZero k (C := Modules F) Nat.prime_two
    (by rw [d]; norm_num)
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let J := (rightModuleMonad (algebra F).X).free
  intro X
  rw [← fusionFPDim_map k J (fun U V => (Functor.Monoidal.μIso J U V).symm)
    (Functor.Monoidal.εIso J).symm]
  exact integral_of_pointed k pt _

private theorem line_of_integral (dim : fusionGlobalFPDim (C := C) k = 4)
    (X : C) [Simple X] (h : ∃ n : ℤ, fusionFPDim k X = n) : IsTensorInvertible X := by
  by_contra nx
  obtain ⟨n,e⟩ := h
  have s := spin_sq_of_four k dim X nx
  rw [e] at s
  have t : n ^ 2 = 2 := by exact_mod_cast s
  rcases (show n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with a|a|a|a|a <;> nlinarith

private theorem center_le_pointed [Fintype (SimpleClass C)]
    (dim : fusionGlobalFPDim (C := C) k = 4) : (Z) ≤ (P) := by
  let := SymmetricFusionCategory.ofExisting k (Z).Category
  intro i hi
  let X : (Z).Category := ⟨i.rep, ((Z).simple_rep i).mpr hi⟩
  apply line_of_integral k dim i.rep
  obtain ⟨n, e⟩ := integral_of_symmetric_over k X
  exact ⟨n, ((Z).fpDim_obj X).symm.trans e⟩

/-- The braiding of any Ising category is nondegenerate. -/
theorem nondegenerate_of_four_nonpointed (dim : fusionGlobalFPDim (C := C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) : IsMugerNondegenerate C := by
  let := SimpleClass.fintype k C
  have ty := generalized_of_four_nonpointed k dim np
  have p : (P).fpDim = 2 := by linarith [ty.global_eq_twice_pointed k]
  apply (isMugerNondegenerate_iff k).mpr
  intro j central
  by_contra nj
  have zj : (Z).mem j := (transparent_iff_simple k j.rep).mpr central
  have two : (Z).fpDim = 2 := by
    apply le_antisymm ((strictMono_fpDim.monotone (center_le_pointed k dim)).trans p.le)
    rw [fpDim_eq_card_of_invertible k _ (fun _ h => center_le_pointed k dim h)]
    have l : ({j, fusionUnitClass k} : Finset (SimpleClass C)) ⊆ Finset.univ.filter (Z).mem := by
      simp [Finset.subset_iff,zj,(Z).unit]
    have c := Finset.card_le_card l
    rw [Finset.card_pair nj] at c
    exact_mod_cast c
  rcases slight_or_center_tannakian (k := k) (C := C) two with ⟨⟨s⟩⟩ | t
  · obtain ⟨i,hi⟩ : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep := by
      by_contra! h
      exact np (fun X _ => (h (.of X)).of_iso (SimpleClass.repOfIso X))
    have eq : (γ).neutralClasses = (P) := by
      have sub : (γ).neutralClasses ≤ (P) := fun _ h => ty.invertible_of_neutral k h
      apply (eq_or_lt_of_le sub).resolve_right
      intro lt
      have b := strictMono_fpDim lt
      rw [← ty.fpDim_sq_eq_neutral k hi, spin_sq_of_four k dim i.rep hi, p] at b
      exact b.false
    let a := s.F.obj (SVec.oddLine k)
    let ia := (SVec.oddLine_invertible k).map s.F
    let := FusionCategory.simpleUnit (C := C) k
    let := ia.simple
    let g := SimpleClass.of a
    let e : g.rep ≅ a := SimpleClass.repOfIso _
    have m : (γ).neutralClasses.mem g := by rw [eq]; exact ia.of_iso e.symm
    obtain ⟨_,⟨u⟩⟩ := (ty.degree_one_iff_stabilizer k hi g).mp m
    have c : Centralizes a i.rep := (s.transparent a).mp (s.F.obj_mem_essImage _) _
    exact SVec.oddLine_tensor_not_iso k s.F i.rep c ⟨whiskerRightIso e.symm _ ≪≫ u⟩
  · have q := integral_of_tannakian_center_two k dim two t
    exact np (fun X _ => line_of_integral k dim X (q X))

end CatLib.FusionGrading
