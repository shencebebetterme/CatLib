/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:05:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneNorm
public import CatLib.FusionCategory.Frobenius.DeligneAction
public import CatLib.FusionCategory.Frobenius.RegularInduction
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.TensorCategory.Module.MultifusionSandwich

/-! # The product subcategory acting on a double coset -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwoSided
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter DeligneTensorProduct InternalHochschild Local
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C Cᴹᵒᵖ
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

abbrev pair (X Y : C) : Q := (T).tensor.obj.obj (X,mop Y)

def labels (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] :
    SimpleClass C × SimpleClass C ≃ SimpleClass (FusionProduct ℂ C Cᴹᵒᵖ) :=
  ((Equiv.refl _).prodCongr (SimpleClass.equivOfEquivalence (unmopEquiv C)).symm).trans
    (pairClasses ℂ C Cᴹᵒᵖ)

def second (i : I) : ((SimpleClass.equivOfEquivalence (unmopEquiv C)).symm i).rep ≅ mop i.rep := by
  let e := SimpleClass.equivOfEquivalence (unmopEquiv C)
  let r := (SimpleClass.mapRepIso (unmopEquiv C).functor (e.symm i)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply i))
  exact (unmopEquiv C).inverse.mapIso r

def labelIso (i j : I) : (labels C (i,j)).rep ≅ pair i.rep j.rep := by
  let k := (SimpleClass.equivOfEquivalence (unmopEquiv C)).symm j
  let G := purePairs ℂ C Cᴹᵒᵖ
  exact pairClassesRepIso ℂ C Cᴹᵒᵖ i k ≪≫
    Functor.Monoidal.μIso G (i.rep,𝟙_ Cᴹᵒᵖ) (𝟙_ C,k.rep) ≪≫
    G.mapIso ((ρ_ i.rep).prod ((λ_ k.rep) ≪≫ second j)) ≪≫ (ofFusionExteriorIso ℂ C Cᴹᵒᵖ).symm.app _

scoped instance envAction : MonoidalLeftAction Q C := multifusionAction ℂ C
scoped instance envLinear : LinearModuleCategory Q C ℂ := multifusionLinearModule ℂ C

def act (X Y Z : C) : (actionRight Q Z).obj (pair X Y) ≅ (X ⊗ Z) ⊗ Y :=
  (multifusionRegularEnvelopingAction ℂ C).iso (X,mop Y) Z

theorem irreducible (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] :
    IsIndecomposableSemisimpleAction (C := FusionProduct ℂ C Cᴹᵒᵖ) (M := C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  refine IsIndecomposableSemisimpleAction.of_simple_generator
    (IsMultifusionCategory.semisimple (k := ℂ)) (𝟙_ C) fun j => ?_
  let e := act j.rep (𝟙_ C) (𝟙_ C) ≪≫ ρ_ _ ≪≫ ρ_ _
  exact ⟨_,e.hom,inferInstance⟩

variable (D E : ClosedSimpleClasses ℂ C)

def product : ClosedSimpleClasses ℂ Q := by
  let P (l : SimpleClass Q) := D.mem ((labels C).symm l).1 ∧ E.mem ((labels C).symm l).2
  have p (i j : I) : P (labels C (i,j)) ↔ D.mem i ∧ E.mem j := by simp [P]
  apply ClosedSimpleClasses.ofTensorClosed ℂ P
  · let i : I := fusionUnitClass ℂ
    let e : (labels C (i,i)).rep ≅ 𝟙_ Q := labelIso i i ≪≫
      (T).tensor.obj.mapIso ((fusionUnitClassRepIso ℂ).prod
        ((unmopEquiv C).inverse.mapIso (fusionUnitClassRepIso ℂ))) ≪≫
      (Functor.Monoidal.εIso (T).tensor.obj).symm
    have eq : labels C (i,i) = fusionUnitClass ℂ := by
      simpa using SimpleClass.of_eq_iff.mpr ⟨e ≪≫ (fusionUnitClassRepIso ℂ).symm⟩
    rw [← eq,p]
    exact ⟨D.unit,E.unit⟩
  intro i j l hi hj h
  obtain ⟨⟨a,b⟩,rfl⟩ := (labels C).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := (labels C).surjective j
  obtain ⟨⟨x,y⟩,rfl⟩ := (labels C).surjective l
  rw [p] at hi hj ⊢
  let e : (labels C (a,b)).rep ⊗ (labels C (c,d)).rep ≅ pair (a.rep ⊗ c.rep) (d.rep ⊗ b.rep) :=
    (labelIso a b ⊗ᵢ labelIso c d) ≪≫
      Functor.Monoidal.μIso (T).tensor.obj (a.rep,mop b.rep) (c.rep,mop d.rep)
  change Module.finrank ℂ (_ ⟶ _ ⊗ _) ≠ 0 at h
  rw [(Linear.homCongr ℂ (labelIso x y) e).finrank_eq,
    ← (deligneHom ℂ T x.rep y.rep (a.rep ⊗ c.rep) (d.rep ⊗ b.rep)).finrank_eq,
    Module.finrank_tensorProduct] at h
  exact ⟨D.mul a c x hi.1 hj.1 (left_ne_zero_of_mul h),E.mul d b y hj.2 hi.2 (right_ne_zero_of_mul h)⟩

theorem pair_mem (i j : I) :
    (product D E).mem (labels C (i,j)) ↔ D.mem i ∧ E.mem j := by
  change (D.mem ((labels C).symm _).1 ∧ E.mem ((labels C).symm _).2) ↔ _
  simp

theorem reverse_trace {X Y : C} [a : ExactPairing X Y] [b : ExactPairing Y X] :
    pairingTrace ℂ (reverseExactPairing Y X) (reverseExactPairing X Y) = pairingTrace ℂ b a := by
  apply (pairingTrace_eq_iff ℂ _ _ _).mpr
  apply Quiver.Hom.unmop_inj
  exact (pairingTrace_eq_iff ℂ b a _).mp rfl

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (FusionProduct ℂ C Cᴹᵒᵖ))]

omit [Fintype (SimpleClass Q)] in
theorem reverse_norm [Fintype (SimpleClass Cᴹᵒᵖ)] (i : I) :
    squaredNormOfIso ℂ (simpleDoubleDualIso ℂ ((SimpleClass.equivOfEquivalence (unmopEquiv C)).symm i)) =
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) := by
  let a := HasRightDual.exact (X := i.rep)
  let b := reversePairing (simpleDoubleDualIso ℂ i)
  rw [← pairingNorm_eq_of_iso ℂ (reverseExactPairing (i.repᘁ : C) i.rep)
    (reverseExactPairing i.rep (i.repᘁ : C)) (second i)]
  rw [pairingNorm,reverse_trace,reverse_trace,mul_comm]
  exact pairingNorm_reverse ℂ _

theorem pair_norm (i j : I) :
    squaredNormOfIso ℂ (simpleDoubleDualIso ℂ (labels C (i,j))) =
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) * squaredNormOfIso ℂ (simpleDoubleDualIso ℂ j) := by
  let := SimpleClass.fintype ℂ Cᴹᵒᵖ
  exact (squaredNorm_pair ℂ i ((SimpleClass.equivOfEquivalence (unmopEquiv C)).symm j) (simpleDoubleDualIso ℂ i) (simpleDoubleDualIso ℂ _)
    (simpleDoubleDualIso ℂ)).trans (congrArg (_ * ·) (reverse_norm j))

omit [Fintype I] [Fintype (SimpleClass Q)] in
theorem pair_fp (i j : I) :
    fusionFPDim ℂ (labels C (i,j)).rep = fusionFPDim ℂ i.rep * fusionFPDim ℂ j.rep :=
  (fusionFPDim_iso ℂ (labelIso i j)).trans ((fusionProduct_objFPDim ℂ C Cᴹᵒᵖ i.rep (mop j.rep)).trans
    (congrArg (_ * ·) (fusionFPDim_reverse ℂ (mop j.rep))))

theorem product_sum {R : Type*} [CommSemiring R] (f : SimpleClass Q → R) (g : I → R)
    (h : ∀ i j, f (labels C (i,j)) = g i * g j) :
    ∑ l ∈ Finset.univ.filter (product D E).mem, f l =
      (∑ i ∈ Finset.univ.filter D.mem, g i) * ∑ j ∈ Finset.univ.filter E.mem, g j := by
  simp only [Finset.sum_filter]
  rw [← (labels C).sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pair_mem,h]
  by_cases a : D.mem i <;> by_cases b : E.mem j <;> simp [a,b]

theorem product_dim :
    (product D E).categoricalDim = D.categoricalDim * E.categoricalDim := by
  rw [← categoricalMass_subcategory,← categoricalMass_subcategory D,← categoricalMass_subcategory E]
  exact product_sum D E (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i))
    (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)) pair_norm

theorem product_fp :
    (product D E).fpDim = D.fpDim * E.fpDim := by
  rw [ClosedSimpleClasses.fpDim_eq_sum,D.fpDim_eq_sum,E.fpDim_eq_sum]
  exact product_sum D E (fun i => fusionFPDim ℂ i.rep ^ 2) (fun i => fusionFPDim ℂ i.rep ^ 2)
    (fun i j => by rw [pair_fp,mul_pow])

end CatLib.Frobenius.TwoSided
