/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:12:21 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPair
public import CatLib.FusionCategory.Witt.SpinCharge

/-! # Recovering the three Ising labels from primitive charge

In global dimension four a primitive sixteenth-root charge determines a
fermion and a unique simple of squared dimension two. The two unit-dimensional
terms in the Gauss sum cancel, leaving the spin twist equal to the charge.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Witt.Model ℂ} {r : RibbonStructure X.C} {z : ℂ}

/-- Unit, fermion and spin ordered according to the branching columns. -/
structure IsingNumbering (X : Witt.Model ℂ) (r : RibbonStructure X.C) (z : ℂ) where
  e : Fin 3 ≃ SimpleClass X.C
  unit : e 0 = fusionUnitClass ℂ
  fermion : IsFermion (e 1).rep
  fixed : Nonempty ((e 1).rep ⊗ (e 2).rep ≅ (e 2).rep)
  spin_sq : fusionFPDim ℂ (e 2).rep ^ 2 = 2
  twist : ∀ i, twistScalar ℂ r (e i) = ![1,-1,z] i

/-- Forgetting the indexing gives the data for condensing a pair of fermions. -/
def IsingNumbering.factor (n : IsingNumbering X r z) (hr : PositiveRibbon r)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) : IsingFactor X z where
  r := r
  positive := hr
  dim := dim
  f := (n.e 1).rep
  s := (n.e 2).rep
  fermion := n.fermion
  simple := inferInstance
  fixed := ⟨β_ _ _ ≪≫ n.fixed.some⟩
  spin := by rw [← twistScalar_smul_id ℂ, n.twist]; rfl

private theorem rep_fermion {f : X.C} [Simple f] (hf : IsFermion f) :
    IsFermion (SimpleClass.of f).rep := by
  let e := SimpleClass.repOfIso f
  refine ⟨⟨asIso (e.hom ⊗ₘ e.hom) ≪≫ hf.square.some⟩, ?_⟩
  apply (cancel_mono (e.hom ⊗ₘ e.hom)).mp
  rw [← BraidedCategory.braiding_naturality, hf.crossing]
  simp

private theorem number_three {I : Type*} [Fintype I] (card : Fintype.card I = 3)
    (u f : I) (ne : u ≠ f) : ∃ e : Fin 3 ≃ I, e 0 = u ∧ e 1 = f := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase u).erase f).card by
    rw [Finset.card_erase_of_mem (by simp [ne.symm]), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,card]; decide)
  have h := Finset.ne_of_mem_erase hs
  have k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
  have inj : Function.Injective (![u,f,s] : Fin 3 → I) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ne,ne.symm,h,k,h.symm,k.symm]
  exact ⟨Equiv.ofBijective (![u,f,s]) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [Fintype.card_fin, card]⟩),rfl,rfl⟩

private theorem spin_fixed (e : Fin 3 ≃ SimpleClass X.C) (inv : IsTensorInvertible (e 1).rep)
    (d₀ : fusionFPDim ℂ (e 0).rep = 1) (d₁ : fusionFPDim ℂ (e 1).rep = 1)
    (d₂ : fusionFPDim ℂ (e 2).rep ^ 2 = 2) :
    Nonempty ((e 1).rep ⊗ (e 2).rep ≅ (e 2).rep) := by
  let := inv.isEquivalence_tensorLeft
  let Y := (e 1).rep ⊗ (e 2).rep
  let : Simple Y := simple_obj (tensorLeft (e 1).rep) _
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of Y)
  have eq : (e i).rep ≅ Y := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso Y
  have dim : fusionFPDim ℂ (e i).rep ^ 2 = 2 := by
    rw [fusionFPDim_iso ℂ eq, fusionFPDim_tensor, d₁, one_mul, d₂]
  have he : i = 2 := by
    fin_cases i
    · norm_num [d₀] at dim
    · norm_num [d₁] at dim
    · rfl
  subst i
  exact ⟨eq.symm⟩

variable [Fintype (SimpleClass X.C)]

private theorem gauss_labelled (hr : PositiveRibbon r) (charge : multiplicativeCentralCharge r = z)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) (e : Fin 3 ≃ SimpleClass X.C) :
    (∑ i : Fin 3, twistScalar ℂ r (e i) * ((fusionFPDim ℂ (e i).rep ^ 2 : ℝ) : ℂ)) =
      2 * z := by
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)] at charge
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at dim
  change (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = 4 at dim
  unfold PositiveRibbon at hr
  have sq : Real.sqrt 4 = 2 := by norm_num
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, dim, sq, Complex.ofReal_ofNat] at charge
  rw [e.sum_comp (fun i => twistScalar ℂ r i * ((fusionFPDim ℂ i.rep ^ 2 : ℝ) : ℂ)), mul_comm]
  simp only [Complex.ofReal_pow]
  exact (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp charge

/-- A dimension-four positive modular category with primitive sixteenth-root
charge admits the standard Ising labels and twists. -/
theorem isingNumbering_of_primitive (hr : PositiveRibbon r)
    (charge : multiplicativeCentralCharge r = z) (prim : IsPrimitiveRoot z 16)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    Nonempty (IsingNumbering X r z) := by
  have np := nonpointed_of_primitive (X := X) hr charge prim dim
  have rank := FusionGrading.rank_of_four_nonpointed dim np
  obtain ⟨f,hf⟩ := (fermionicFour_of_primitive (X := X) hr charge prim dim).fermion
  let := hf.simple
  have ne : fusionUnitClass ℂ ≠ SimpleClass.of f := by
    intro h
    exact hf.ne_unit ⟨(SimpleClass.repOfIso f).symm ≪≫
      eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ fusionUnitClassRepIso ℂ⟩
  obtain ⟨e,hu,he⟩ := number_three rank _ _ ne
  have hf' : IsFermion (e 1).rep := by rw [he]; exact rep_fermion (X := X) hf
  have d₀ : fusionFPDim ℂ (e 0).rep = 1 := by
    rw [hu,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  have d₁ := fusionFPDim_rep_of_invertible ℂ (e 1) hf'.invertible
  have d₂ : fusionFPDim ℂ (e 2).rep ^ 2 = 2 := by
    have h := dim
    rw [fusionGlobalFPDim_numbering ℂ e] at h
    simp only [Fin.sum_univ_three,d₀,d₁,one_pow] at h
    linarith
  have t₀ : twistScalar ℂ r (e 0) = 1 := hu ▸ twistScalar_vacuum r
  have t₁ : twistScalar ℂ r (e 1) = -1 := by
    let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
    let : Simple ((e 1).rep ⊗ (e 1).rep) := Simple.of_iso hf'.square.some
    apply smul_left_injective ℂ (id_nonzero ((e 1).rep ⊗ (e 1).rep))
    dsimp only
    rw [← hr.self_braiding_eq_twist (e 1) d₁, hf'.crossing, neg_one_smul]
  have t₂ : twistScalar ℂ r (e 2) = z := by
    have h := gauss_labelled (X := X) hr charge dim e
    rw [Fin.sum_univ_three,t₀,t₁,d₀,d₁,d₂] at h
    norm_num at h
    linear_combination h / 2
  refine ⟨e,hu,hf',spin_fixed (X := X) e hf'.invertible d₀ d₁ d₂,d₂,?_⟩
  intro i
  fin_cases i
  · exact t₀
  · exact t₁
  · exact t₂

end CatLib.ModularHeight
