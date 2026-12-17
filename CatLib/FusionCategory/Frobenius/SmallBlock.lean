/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 12:57:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallSpectrum
public import CatLib.FusionCategory.Frobenius.LocalBlockMass
public import CatLib.FusionCategory.Frobenius.RegularInduction
public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedSymmetry
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Proposition 10.8 for a single rectangular simple -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita PivotalPair
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion action Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
local notation "B" => Block u u
local notation "M" => Block u v
local notation "I" => SimpleClass M
local notation "J" => SimpleClass B

def incidence (F : M) (i : I) (j : J) : ℕ :=
  Module.finrank ℂ (j.rep ⟶ homObj i.rep F)

omit [Simple U] [Simple V] in
theorem block_rank (X Y : M) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (X.obj ⟶ Y.obj) := by
  let e : (X ⟶ Y) ≃ₗ[ℂ] (X.obj ⟶ Y.obj) :=
    { toFun := fun f => f.hom
      invFun := (block u v).homMk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

theorem incidence_row [Fintype I] [Nonempty I] [Fintype J] (F : M)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := B) ℂ d)
    (nd : Local.mass d = fusionGlobalFPDim (C := B) ℂ) (i : I) :
    ∑ j : J, (incidence F i j : ℝ) * fusionFPDim ℂ j.rep = d F * d i.rep := by
  let := linear u v
  rw [mul_comm,← Local.internalHom_fpDim hd (Local.block_ind u v) (semisimple u v) nd
    (internalHom i.rep) F, fusionFPDim_sum_simples]
  rfl

omit [Simple V] in
theorem incidence_column [Fintype I] (F : M) [Simple F]
    {d : M → ℝ} (hd : IsModuleFPDimension (C := B) ℂ d) (j : J) :
    ∑ i : I, (incidence F i j : ℝ) * d i.rep = d F * fusionFPDim ℂ j.rep := by
  let := linear u v
  let X := (j.repᘁ : B)
  have e (i : I) : incidence F i j = Module.finrank ℂ (X ⊙ₗ F ⟶ i.rep) := by
    let : (actionRight B i.rep).Additive := Functor.additive_of_preserves_binary_products _
    rw [incidence, (ModuleInternalHom.actingHomLinearEquiv ℂ (internalHom i.rep F) j.rep).finrank_eq,
      show Module.finrank ℂ (j.rep ⊙ₗ i.rep ⟶ F) = Module.finrank ℂ (F ⟶ j.rep ⊙ₗ i.rep) by
        let := simple_underlying u v F
        rw [block_rank,block_rank, simple_hom_finrank_swap ℂ F.obj]]
    exact (LinearAdjunction.homEquiv ℂ (actionDualAdjunction M j.rep X) F i.rep).finrank_eq
  simp_rw [e]
  rw [Local.dim_sum hd (semisimple u v),hd.action,fusionFPDim_dual_rep,mul_comm]

def oddLabels (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A)) : SimpleClass (Block u v) ≃ Labels v u :=
  (oppositeEquiv u v).trans (labelsEquiv v u)

def oddRep (i : I) : (oddLabels u v i).val.rep ≅ (i.rep.objᘁ : A) :=
  labelsEquiv_rep v u _ ≪≫ (block v u).ι.mapIso (oppositeEquiv_rep u v i)

attribute [local instance] simple_underlying

theorem incidence_eq (F : M) [Simple F] (i : I) (j : J) :
    incidence F i j = Module.finrank ℂ ((labelsEquiv u u j).val.rep ⟶
      (SimpleClass.of F.obj).rep ⊗ (oddLabels u v i).val.rep) := by
  let := simple_underlying u v F
  exact (block_rank j.rep (homObj i.rep F)).trans (Linear.homCongr ℂ (labelsEquiv_rep u u j)
    (SimpleClass.repOfIso F.obj ⊗ᵢ oddRep i)).finrank_eq.symm


theorem norm_bound_and_conjugacy (F : M) [Simple F] :
    ‖squared u v F.obj‖ ≤ fusionFPDim ℂ (homObj F F) ∧
    (fusionFPDim ℂ (homObj F F) < 4 → ConjugateMass (squared u v F.obj)
      (fusionFPDim ℂ (homObj F F))) := by
  let := finite u v
  let := linear u v
  let := SimpleClass.fintype ℂ A
  let := SimpleClass.fintype ℂ M
  let := SimpleClass.fintype ℂ B
  let : Nonempty I := ⟨SimpleClass.of F⟩
  obtain ⟨d,⟨hd,nd⟩,_⟩ := existsUnique_moduleFPDimension ℂ (Local.block_ind u v) (semisimple u v)
  obtain ⟨l,p,good⟩ := exists_balanced_functional (C := A) ℂ
  let a := SimpleClass.of F.obj
  have ha : block u v a.rep := block_of_retract u v (Retract.ofIso (SimpleClass.repOfIso F.obj)) F.property
  let b (i : I) (j : J) := signedMultiplicity ℂ (simplePair p (labelsEquiv u u j).val)
    (simplePair p a ⊗ simplePair p (oddLabels u v i).val)
  have count (i : I) (j : J) : (b i j).natAbs ≤ incidence F i j ∧
      (incidence F i j = 1 → (b i j).natAbs = 1) := by
    let X := simplePair p (labelsEquiv u u j).val
    let Y := simplePair p a ⊗ simplePair p (oddLabels u v i).val
    have le := (homSpace ℂ X Y).finrank_le
    rw [incidence_eq]
    change (signedMultiplicity ℂ X Y).natAbs ≤ Module.finrank ℂ (X.obj ⟶ Y.obj) ∧
      (Module.finrank ℂ (X.obj ⟶ Y.obj) = 1 → (signedMultiplicity ℂ X Y).natAbs = 1)
    unfold signedMultiplicity
    omega
  let x (i : I) := degree v p (oddLabels u v i).val
  let y (j : J) := degree u p (labelsEquiv u u j).val
  have nz {W : A} [Simple W] (w : Retract W (𝟙_ A)) (i : Labels w u) :
      degree w p i.val ≠ 0 := by
    have h := blockNorm_ne_zero ℂ w u i.property
    rw [norm_eq_mul w u p] at h
    exact left_ne_zero_of_mul h
  have h := blockNorm_totallyPositive ℂ u v ha
  rw [norm_eq_mul u v p] at h
  have c := SmallGraph.rectangular (incidence F) b (fun i j => (count i j).1)
    (fun i j => (count i j).2) (fun i => d i.rep) (fun j => fusionFPDim ℂ j.rep)
    hd.simple_pos (fusionFPDim_rep_pos ℂ) (incidence_row F hd nd) (incidence_column F hd)
    x y (fun i => nz v _) (fun j => nz u _) (degree u p a) (reverseDegree v p a)
    (fun i => ((labelsEquiv u u).sum_comp _).trans (signed_forward u v u l p good ha (oddLabels u v i)))
    (fun j => ((oddLabels u v).sum_comp _).trans (signed_reverse u v u l p good ha (labelsEquiv u u j)))
    h.1 h.2
  rw [← norm_eq_mul u v p] at c
  rw [← squared_iso u v (SimpleClass.repOfIso F.obj),Local.block_fpDim u v hd nd]
  exact ⟨c.1,fun e => c.2 (by nlinarith)⟩



/-- The endpoint four follows from equality on the integral subcategory.
Every individual deficit is nonnegative and their sum on the orbit is zero. -/
theorem integral_end (F : M) [Simple F]
    (h : ∃ n : ℤ, fusionFPDim ℂ (homObj F F) = n) :
    squared u v F.obj = ↑(fusionFPDim ℂ (homObj F F)) := by
  let := finite u v
  let := SimpleClass.fintype ℂ M
  let := SimpleClass.fintype ℂ B
  let E := integralClasses ℂ B
  let := SimpleClass.fintype ℂ E.Category
  have mem : E.property (homObj F F) := (integralClasses_iff ℂ _).mpr h
  have hi (i : SimpleClass E.Category) : ∃ n : ℤ, fusionFPDim ℂ i.rep = n := by
    rw [E.fpDim_obj]
    exact (integralClasses_iff ℂ _).mp i.rep.property
  choose n hn using hi
  have hw : IsWeaklyIntegralFusion (C := E.Category) ℂ := by
    refine ⟨∑ i, n i ^ 2,?_⟩
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass E.Category)),Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hn,Int.cast_pow]; rfl
  obtain ⟨t,ht⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral hw
  have eq : E.categoricalDim = (E.fpDim : ℂ) := (E.categoricalDim_eq_intrinsic t).trans ht
  let c (i : I) := squared u v i.rep.obj
  let q (i : I) := fusionFPDim ℂ (homObj i.rep i.rep)
  let P (i : I) := E.property (homObj F i.rep)
  let a (i : I) := if P i then (c i).re else 0
  let b (i : I) := if P i then q i else 0
  have ab : ∑ i, a i = ∑ i, b i := by
    rw [categoricalDim_block_sum F E mem (fun i => (semisimple_iso_doubleDual ℂ
      (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some),
      Local.fpDim_block_sum u v E F mem] at eq
    have re := congrArg Complex.re eq
    rw [Complex.re_sum, Complex.ofReal_re] at re
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) re
    unfold a c P
    split_ifs <;> rfl
  have le (i : I) (_ : i ∈ Finset.univ) : a i ≤ b i := by
    unfold a b
    split_ifs
    · exact (Complex.re_le_norm _).trans (norm_bound_and_conjugacy i.rep).1
    exact le_rfl
  have hf := (Finset.sum_eq_sum_iff_of_le le).mp ab (SimpleClass.of F) (Finset.mem_univ _)
  let e := SimpleClass.repOfIso F
  have hf' : P (SimpleClass.of F) := E.property.prop_of_iso (Local.homObj_iso u v F e).symm mem
  let e' : (SimpleClass.of F).rep.obj ≅ F.obj := (block u v).ι.mapIso e
  simp only [a,b,hf',ite_true,c,q] at hf
  rw [squared_iso u v e',fusionFPDim_iso ℂ (Local.end_iso u v e)] at hf
  have pos := (blockNorm_totallyPositive ℂ u v (i := SimpleClass.of F.obj)
    (block_of_retract u v (Retract.ofIso (SimpleClass.repOfIso F.obj)) F.property)).1
  obtain ⟨z,_,hz⟩ := pos.choose_spec (algebraicClosure ℚ ℂ).val
  have hz' : squared u v F.obj = (z : ℂ) := (squared_iso u v (SimpleClass.repOfIso F.obj)).symm.trans hz
  rw [hz',Complex.ofReal_re] at hf
  rw [hz',hf]

theorem small_end (F : M) [Simple F] (small : fusionFPDim ℂ (homObj F F) ≤ 4) :
    ConjugateMass (squared u v F.obj) (fusionFPDim ℂ (homObj F F)) := by
  rcases small.eq_or_lt with h|h
  · exact ⟨AlgEquiv.refl,integral_end F ⟨4,by rw [h]; norm_num⟩⟩
  exact (norm_bound_and_conjugacy F).2 h

end CatLib.Frobenius.LocalBlock
