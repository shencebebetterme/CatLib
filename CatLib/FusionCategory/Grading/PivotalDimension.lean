/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:14:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionRing.Grading.CharacterDimension
public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # The intrinsic dimension of the neutral component (EGNO 8.23.12) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] neutralFusionCategory
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "B" => γ.Component 1

/-- For a faithful grading of a pivotal fusion category, the intrinsic
dimension of the whole category is |G| times that of the neutral part.
No pivotal structure on the neutral part is required as input. -/
theorem categoricalDim_of_pivotal (faith : γ.IsFaithful) (p : PivotalStructure C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k) * categoricalDimOfIso k t := by
  let R := fusionBasedRingData (C := C) k
  let d (i : SimpleClass C) := pivotalDimension k p i.rep
  have dual (i : SimpleClass C) : d (R.dual i) = pivotalDimension k p (i.repᘁ : C) := by
    let := simple_rightDual k i.rep
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p (SimpleClass.repOfIso (i.repᘁ : C)))
  have prod (i j : SimpleClass C) : ∑ l, (R.coeff i j l : k) * d l = d i * d j := by
    have n (l : SimpleClass C) : R.coeff i j l = (fusionMultiplicity k i.rep j.rep l.rep : ℤ) :=
      fusionClassBasis_mul_coeff k i j l
    simp_rw [n, Int.cast_natCast]
    exact (pivotalDimension_sum_simples k p (i.rep ⊗ j.rep)).symm.trans
      (pivotalDimension_tensor k p i.rep j.rep)
  have wt := R.characterWeight_eq_card_mul_neutral γ d prod faith
    (fun i => simple_quantumDimension_ne_zero (X := i.rep) k (p.iso.app i.rep))
  have total : categoricalDimOfIso k s = ∑ i, d i * d (R.dual i) := by
    rw [categoricalDimOfIso_eq_pivotal_sum k p]
    simp only [dual, d]
  rw [total, wt]
  congr 1
  let := SimpleClass.fintype k B
  let F := (γ.component k C 1).ι
  have terms (i : SimpleClass B) : squaredNormOfIso k (t i) =
      d ((γ.componentSimpleEquiv 1 i).val) * d (R.dual ((γ.componentSimpleEquiv 1 i).val)) := by
    let : Simple (F.obj i.rep) := γ.simple_underlying i.rep
    let := γ.simple_underlying i.rep
    let u := (γ.componentSimpleEquiv 1 i).val
    let e : u.rep ≅ i.rep.obj := SimpleClass.repOfIso i.rep.obj
    rw [dual]
    calc
      _ = squaredNormOfIso k (p.iso.app (F.obj i.rep)) := (squaredNormOfIso_map k F (t i) (p.iso.app (F.obj i.rep))).symm
      _ = squaredNormOfIso k (p.iso.app u.rep) := (squaredNormOfIso_congr k e _ _).symm
      _ = _ := squaredNorm_pivotal k p u.rep
  unfold BasedRingData.componentCharacterWeight BasedRingData.componentPairing categoricalDimOfIso
  rw [← Finset.sum_filter]
  symm
  calc
    _ = ∑ i : SimpleClass B, d ((γ.componentSimpleEquiv 1 i).val) *
        d (R.dual ((γ.componentSimpleEquiv 1 i).val)) := Finset.sum_congr (by ext; simp) fun i _ => terms i
    _ = ∑ i : {i : SimpleClass C // γ.degree i = 1}, d i.val * d (R.dual i.val) :=
      Fintype.sum_equiv (γ.componentSimpleEquiv 1) _ _ fun _ => rfl
    _ = _ := (Finset.sum_subtype (Finset.univ.filter (fun i => γ.degree i = 1))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun i => d i * d (R.dual i))).symm

omit [Fintype G] in
private theorem neutralEval (X : B) :
    (ε_ X (Xᘁ)).hom = ε_ X.obj (X.objᘁ) := by
  let F := (γ.component k C 1).ι
  change F.map (F.preimage (X := Xᘁ ⊗ X) (Y := 𝟙_ B) (𝟙 _ ≫ ε_ X.obj (X.objᘁ) ≫ 𝟙 _)) = _
  simp

omit [Fintype G] in
private theorem neutralCoeval (X : B) :
    (η_ X (Xᘁ)).hom = η_ X.obj (X.objᘁ) := by
  let F := (γ.component k C 1).ι
  change F.map (F.preimage (X := 𝟙_ B) (Y := X ⊗ Xᘁ) (𝟙 _ ≫ η_ X.obj (X.objᘁ) ≫ 𝟙 _)) = _
  simp

omit [Fintype G] in
private theorem neutralMate {X Y : B} (f : X ⟶ Y) : (fᘁ).hom = (f.hom)ᘁ := by
  unfold rightAdjointMate
  change (ρ_ _).inv ≫ _ ◁ (η_ X (Xᘁ)).hom ≫ _ ◁ f.hom ▷ _ ≫
    (α_ _ _ _).inv ≫ (ε_ Y (Yᘁ)).hom ▷ _ ≫ (λ_ _).hom = _
  rw [neutralEval, neutralCoeval]
  rfl

/-- The pivot restricts because duals, tensor products and their structural
maps on the neutral component are inherited from the graded category. -/
def neutralPivotal (p : PivotalStructure C) : PivotalStructure B where
  iso := NatIso.ofComponents (fun X => (γ.component k C 1).isoMk (p.iso.app X.obj))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      change f.hom ≫ p.iso.hom.app Y.obj = p.iso.hom.app X.obj ≫ (rightAdjointMate (rightAdjointMate f)).hom
      rw [neutralMate, neutralMate]
      exact p.iso.hom.naturality f.hom)
  tensor X Y := by
    apply ObjectProperty.hom_ext
    change p.iso.hom.app (X.obj ⊗ Y.obj) = (p.iso.hom.app X.obj ⊗ₘ p.iso.hom.app Y.obj) ≫
      (doubleDualTensor X Y).hom.hom
    rw [p.tensor]
    congr 1
    have cap (T : B) : ε_ T (Tᘁ) = (γ.component k C 1).homMk (ε_ T.obj (T.objᘁ)) :=
      ObjectProperty.hom_ext _ (neutralEval γ T)
    have cup (T : B) : η_ T (Tᘁ) = (γ.component k C 1).homMk (η_ T.obj (T.objᘁ)) :=
      ObjectProperty.hom_ext _ (neutralCoeval γ T)
    simp only [doubleDualTensor, Iso.trans_hom, Iso.symm_hom, dualIso, rightDualTensorIso, rightDualIso,
      rightAdjointMate, ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, cup, cap]
    rfl

attribute [local instance] centerRigid FusionCategory.center fusionCategory_center

/-- EGNO 8.23.12 for any pivotal fusion category. The pivot on the neutral
component comes from restriction. -/
theorem centerCategoricalDim_of_pivotal [CharZero k] (faith : γ.IsFaithful) (p : PivotalStructure C)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (t : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual (Center B)).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k)^2 * categoricalDimOfIso k t := by
  let := SimpleClass.fintype k B
  let a := simpleDoubleDualIso (C := C) k
  let b := simpleDoubleDualIso (C := B) k
  rw [center_dimension_square (C := C) (k := k) a s,
    center_dimension_square (C := B) (k := k) b t,
    γ.categoricalDim_of_pivotal faith p a b, mul_pow]

end CatLib.FusionGrading
