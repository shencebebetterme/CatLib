/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:10:36 +08:00
-/
module

public import CatLib.FusionCategory.Braid.DualCrossing
public import CatLib.FusionCategory.Braid.CommonBoson
public import CatLib.FusionCategory.Symmetric.SkewLine
public import CatLib.FusionCategory.Symmetric.DrinfeldTrace
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.Models.RankFive.Verification
public import CatLib.Modular.RibbonModularRelation
public import CatLib.Modular.AlgebraicGaussSums

/-!
# The twisted S₄ fusion table has no braided realization

The two three-dimensional simples are dual and differ by a transparent
boson. Their crossing eigenvalues in the square of one of them must
agree. The positive trace then forces all twists to be trivial and the
invertible channel to be alternating. This contradicts odd dimension
in the resulting Tannakian category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TwistedS4

private theorem aligned (z : ℂ) (norm : ‖z‖ = 1) (re : z.re = 1) : z = 1 := by
  exact Complex.ext re (Complex.abs_re_eq_norm.mp (by rw [re,abs_one,norm]))

private theorem trace_equality {a b c t x : ℂ} (a2 : a ^ 2 = 1) (b2 : b ^ 2 = x)
    (c2 : c ^ 2 = t) (nt : ‖t‖ = 1) (nx : ‖x‖ = 1)
    (eq : t ^ 2 * 3 = a + 2 * b + 6 * c) : t = 1 ∧ x = 1 ∧ a = -1 := by
  have norm (z : ℂ) (h : ‖z ^ 2‖ = 1) : ‖z‖ = 1 := by
    rw [norm_pow] at h
    nlinarith [norm_nonneg z]
  have nc := norm c (by rw [c2,nt])
  have na := norm a (by rw [a2,norm_one])
  have nb := norm b (by rw [b2,nx])
  have nz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [nc]; norm_num)
  have ua : ‖-a / c‖ = 1 := by rw [norm_div,norm_neg,nc,na,div_one]
  have ub : ‖-b / c‖ = 1 := by rw [norm_div,norm_neg,nc,nb,div_one]
  have ut : ‖t ^ 2 / c‖ = 1 := by rw [norm_div,norm_pow,nt,nc,one_pow,div_one]
  have e : (-a / c) + 2 * (-b / c) + 3 * (t ^ 2 / c) = 6 := by
    field_simp
    linear_combination eq
  have r := congrArg Complex.re e
  norm_num [Complex.mul_re] at r
  have le (z : ℂ) (h : ‖z‖ = 1) : z.re ≤ 1 := (Complex.re_le_norm z).trans h.le
  have aa := le _ ua
  have bb := le _ ub
  have tt := le _ ut
  have ea := (div_eq_one_iff_eq nz).mp (aligned _ ua (by linarith))
  have eb := (div_eq_one_iff_eq nz).mp (aligned _ ub (by linarith))
  have et := (div_eq_one_iff_eq nz).mp (aligned _ ut (by linarith))
  have t1 : t = 1 := by rw [← c2,← ea,neg_sq,a2]
  have c1 : c = 1 := by rw [← et,t1,one_pow]
  rw [c1] at ea eb
  exact ⟨t1,by rw [← b2,neg_eq_iff_eq_neg.mp eb,neg_sq,one_pow],neg_eq_iff_eq_neg.mp ea⟩

private def row : Fin 5 → ℕ := ![1,1,2,3,3]

private theorem character : (table .lpr24).DimensionCharacter (fun i => (row i : ℝ)) := by
  have eq : (∀ i, 0 < row i) ∧ ∀ i j, row i * row j =
      ∑ k, table .lpr24 i j k * row k := by decide +kernel
  exact ⟨fun i => by exact_mod_cast eq.1 i, fun i j => by exact_mod_cast eq.2 i j⟩

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = table .lpr24)
set_option quotPrecheck false
local notation "g" => (e 1).rep
local notation "X" => (e 2).rep
local notation "Y" => (e 3).rep
local notation "W" => (e 4).rep

include h in
private theorem dim (i : Fin 5) : fusionFPDim ℂ (e i).rep = row i := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [← categoryTable_fpDim ℂ e,h,character.fpDim_eq]

include h in
private theorem positive : ∃ r : RibbonStructure C, PositiveRibbon r := by
  let := Fintype.ofEquiv (Fin 5) e
  apply pseudoUnitary_iff_positiveRibbon.mp
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  refine ⟨24,?_⟩
  rw [fusionGlobalFPDim_numbering ℂ e]
  norm_num [Fin.sum_univ_five,dim e h,row]

include h in
private theorem dual_eq : e 4 = fusionDualClass ℂ (e 3) :=
  ((table_laws .lpr24).simple_labels ℂ e h).2 3

include h in
private theorem occurrence (a b c : Fin 5) (p : 0 < table .lpr24 a b c) :
    ∃ f : (e c).rep ⟶ (e a).rep ⊗ (e b).rep, f ≠ 0 := by
  have q : 0 < categoryTable ℂ e a b c := by rw [h]; exact p
  exact Module.finrank_pos_iff_exists_ne_zero.mp q

include h in
private theorem tensor_line (i j : Fin 5) (p : 0 < table .lpr24 1 i j) :
    Nonempty (g ⊗ (e i).rep ≅ (e j).rep) := by
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ (e 1) (by norm_num [dim e h,row])
  let := inv.isEquivalence_tensorLeft
  let : Simple (g ⊗ (e i).rep) := simple_obj (tensorLeft g) _
  obtain ⟨f,nz⟩ := occurrence e h 1 i j p
  let := isIso_of_hom_simple nz
  exact ⟨(asIso f).symm⟩

include h in
private theorem cen (i : Fin 5) (p : 0 < table .lpr24 3 4 i) :
    Centralizes g (e i).rep := by
  let := Fintype.ofEquiv (Fin 5) e
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ (e 1) (by norm_num [dim e h,row])
  apply DegreeTwo.centralizes_entry (k := ℂ) (i := e 3) inv
  unfold DegreeTwo.contains
  rw [← dual_eq e h,PositiveBasis.Occurs,fusion_coeff_ne_zero_iff]
  exact occurrence e h _ _ _ p

include h in
private theorem tg (r : RibbonStructure C) : twistScalar ℂ r (e 1) = 1 :=
  DegreeTwo.twist_one r
    (tensorInvertible_of_fusionFPDim_sq ℂ (e 1) (by norm_num [dim e h,row]))
    (cen e h 2 (by decide)) (tensor_line e h 2 2 (by decide)).some

include h in
private theorem scalar (r : RibbonStructure C) (pos : PositiveRibbon r) :
    (∀ j : SimpleClass C, twistScalar ℂ r j = 1) ∧
    ∀ f : g ⟶ Y ⊗ Y, f ≫ (β_ Y Y).hom = -f := by
  let := Fintype.ofEquiv (Fin 5) e
  let : HasSchurDecomposition C := IsMultifusionCategory.schur ℂ
  have count (j : Fin 5) : fusionMultiplicity ℂ Y Y (e j).rep = table .lpr24 3 3 j := by
    change categoryTable ℂ e 3 3 j = _
    rw [h]
  have small (j : SimpleClass C) : fusionMultiplicity ℂ Y Y j.rep ≤ 1 := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [count]
    exact (by decide : ∀ k, table .lpr24 3 3 k ≤ 1) i
  obtain ⟨z,act,sq,trace⟩ := crossing_spectrum ℂ r (e 3) small
  have pair : z (e 3) = z (e 4) := by
    let du : W ≅ (Yᘁ : C) :=
      eqToIso (congrArg SimpleClass.rep (dual_eq e h)) ≪≫ fusionDualClassRepIso ℂ (e 3)
    let : ExactPairing Y W := exactPairingCongrRight du
    let uu : g ⊗ g ≅ 𝟙_ C := (tensor_line e h 1 0 (by decide)).some ≪≫
      eqToIso (congrArg SimpleClass.rep ((table_laws .lpr24).simple_labels ℂ e h).1) ≪≫
      fusionUnitClassRepIso ℂ
    have boson : (β_ g g).hom = 𝟙 _ := by
      rw [pos.self_braiding_eq_twist (e 1) (by norm_num [dim e h,row]),tg e h,one_smul]
    obtain ⟨i,ne⟩ := occurrence e h 3 3 3 (by decide)
    obtain ⟨p,sp⟩ := HasSchurDecomposition.exists_retraction_of_simple ne
    exact dual_crossing_eq (tensor_line e h 3 4 (by decide)).some uu (cen e h 3 (by decide))
      boson (twistScalar ℂ r (e 3)) i p sp (act (e 3) i) (act (e 4))
  have tr : twistScalar ℂ r (e 3) ^ 2 * 3 =
      z (e 1) + 2 * z (e 2) + 6 * z (e 3) := by
    rw [← Equiv.sum_comp e,Fin.sum_univ_five] at trace
    have d (j : Fin 5) : ribbonSimpleDimensionOver ℂ r (e j) = row j := by
      rw [show ribbonSimpleDimensionOver ℂ r (e j) = _ from pos (e j),dim e h]
      simp
    have weights (j : Fin 5) : fusionMultiplicity ℂ Y Y (e j).rep =
        ![0,1,1,1,1] j := (count j).trans ((by decide : ∀ k,
          table .lpr24 3 3 k = ![0,1,1,1,1] k) j)
    norm_num [weights,d,← pair,row] at trace
    linear_combination trace
  have q (j : Fin 5) (p : 0 < table .lpr24 3 3 j) :
      z (e j) ^ 2 = twistScalar ℂ r (e j) := sq (e j) (by rw [count]; exact p)
  obtain ⟨u,v,w⟩ := trace_equality ((q 1 (by decide)).trans (tg e h r))
    (q 2 (by decide)) (q 3 (by decide)) (ribbonTwist_norm_one r _) (ribbonTwist_norm_one r _) tr
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    fin_cases i
    · exact ((table_laws .lpr24).simple_labels ℂ e h).1.symm ▸ twistScalar_vacuum_over ℂ r
    · exact tg e h r
    · exact v
    · exact u
    · exact (congrArg (twistScalar ℂ r) (dual_eq e h)).trans ((ribbonTwist_dual r _).trans u)
  · intro f
    have y := act (e 1) f
    rwa [u,one_smul,w,neg_smul,one_smul] at y

include h in
theorem impossible : False := by
  obtain ⟨r,pos⟩ := positive e h
  obtain ⟨tw,neg⟩ := scalar e h r pos
  have trivial (A : C) : r.θ.hom.app A = 𝟙 _ := by
    change r.θ.hom.app A = 𝟙 A
    apply hom_ext_from_simple ℂ
    intro i u
    have ni : u ≫ r.θ.hom.app A = r.θ.hom.app i.rep ≫ u := r.θ.hom.naturality _
    rw [ni,← twistScalar_smul_id ℂ r i,tw i,one_smul]
    simp only [Functor.id_obj,Category.id_comp,Category.comp_id]
  let sym : SymmetricCategory C :=
    { toBraidedCategory := inferInstance
      symmetry := by
        intro A B
        have eq := r.tensor A B
        simp only [trivial,Functor.id_obj,id_tensorHom,whiskerLeft_id,Category.comp_id] at eq
        exact eq.symm }
  have pos' : IsPositiveSymmetricOver ℂ C := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    refine ⟨row j,?_⟩
    have q := pos (e j)
    change quantumDimension ℂ (r.θ.hom.app (e j).rep ≫ (drinfeldIso (e j).rep).hom) = _ at q
    rw [trivial,Category.id_comp,dim e h] at q
    rw [symmetricDimension_eq_drinfeldDimension]
    exact q.trans (by simp)
  let : HasSchurDecomposition C := IsMultifusionCategory.schur ℂ
  obtain ⟨i,nz⟩ := occurrence e h 3 3 1 (by decide)
  obtain ⟨p,sp⟩ := HasSchurDecomposition.exists_retraction_of_simple nz
  have skew : (β_ Y Y).hom ≫ p = -p := by
    apply hom_ext_from_simple ℂ
    intro j v
    by_cases same : j = e 1
    · subst j
      rw [← Category.assoc,neg v,Preadditive.neg_comp,Preadditive.comp_neg]
    · have z (q : j.rep ⟶ g) : q = 0 := by
        by_contra n
        let := isIso_of_hom_simple n
        exact same (SimpleClass.eq_of_iso (asIso q))
      exact (z _).trans (z _).symm
  have q := pos'.isTannakian.skew_line_eq_zero (by norm_num [dim e h,row])
    (n := 3) (dim e h 3) (by decide) p skew
  rw [q,Limits.comp_zero] at sp
  exact id_nonzero g sp.symm

end TwistedS4

/-- The multiplicity-free LPR table of dimension 24 cannot carry a
braiding in any complex fusion category. -/
theorem no_lpr24 {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (h : FusionTable.Relabels (categoryRule ℂ C) (table .lpr24)) : False := by
  obtain ⟨e,eq⟩ := h.symm
  exact TwistedS4.impossible e (funext fun i => funext fun j => funext fun k => (eq i j k).symm)

end CatLib.RankFive
