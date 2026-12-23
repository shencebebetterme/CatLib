/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:51:25 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Integral
public import CatLib.FusionCategory.Characters.Fourier.Duality

/-! # Dual conjugation of the natural central action -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
local notation "o" => fusionUnitClass (C := C) k
open CharacterProjector Integrals
local notation "η₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
local notation "μ₀" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))

theorem simple_action (v : SimpleClass C → k) (i : SimpleClass C) :
    operate k a (elements k a p v) i.rep = v i • 𝟙 i.rep := by
  rw [operate,elements_action,Linear.comp_smul,Iso.inv_hom_id]

theorem action_iso (v : SimpleClass C → k) (i : SimpleClass C) {X : C} (e : i.rep ≅ X) :
    operate k a (elements k a p v) X = v i • 𝟙 X := by
  apply (cancel_epi e.hom).mp
  rw [operate_natural,simple_action,Linear.smul_comp,Linear.comp_smul,id_comp,comp_id]

theorem simple_antipode (x : 𝟙_ C ⟶ (A)) (X : C) [Simple X] :
    operate k a (antipode k a p x) (Xᘁ : C) = rightAdjointMate (operate k a x X) := by
  obtain ⟨v,rfl⟩ := (elements k a p).surjective x
  let i := SimpleClass.of X
  let e : i.rep ≅ X := SimpleClass.repOfIso X
  let := simple_rightDual k i.rep
  let f : ((D) i).rep ≅ (Xᘁ : C) := SimpleClass.repOfIso (i.repᘁ : C) ≪≫ dualIso e.symm
  rw [antipode,LinearEquiv.symm_apply_apply,action_iso k a p _ _ f,dual_dual,
    action_iso k a p _ _ e]
  simp [rightAdjointMate]

/-- Definition 3.6 on every object. In CatLib the dual with evaluation
X* ⊗ X → 1 is written Xᘁ. -/
theorem antipode_action (x : 𝟙_ C ⟶ (A)) (X : C) :
    operate k a (antipode k a p x) (Xᘁ : C) = rightAdjointMate (operate k a x X) := by
  obtain ⟨m,V,h,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let j (i : Fin m) := biproduct.ι V i ≫ e.inv
  let q (i : Fin m) := e.hom ≫ biproduct.π V i
  have t : (∑ i, rightAdjointMate (j i) ≫ rightAdjointMate (q i)) = 𝟙 (Xᘁ : C) := by
    simp_rw [← comp_rightAdjointMate,← rightMate_sum]
    simp only [j,q,assoc,← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π V _),← Preadditive.sum_comp,biproduct.total,
      id_comp,e.hom_inv_id,rightAdjointMate_id]
  suffices w : ∀ i, rightAdjointMate (q i) ≫ operate k a (antipode k a p x) (Xᘁ : C) =
      rightAdjointMate (q i) ≫ rightAdjointMate (operate k a x X) by
    have u := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      congrArg (fun f => rightAdjointMate (j i) ≫ f) (w i)
    simp only [← assoc,← Preadditive.sum_comp,t,id_comp] at u
    exact u
  intro i
  let := h i
  rw [operate_natural,simple_antipode,← comp_rightAdjointMate,← comp_rightAdjointMate,
    operate_natural]

theorem antipode_projector (i : SimpleClass C) :
    antipode k a p (projector k a p i) = projector k a p ((D) i) := by
  rw [projector,antipode,LinearEquiv.symm_apply_apply,projector]
  apply congrArg (elements k a p)
  funext j
  by_cases e : j = (D) i
  · simp [e,dual_dual]
  have h : (D) j ≠ i := fun t => e ((dual_dual k j).symm.trans (congrArg (D) t))
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne e]

theorem antipode_involutive : Function.Involutive (antipode k a p) := by
  intro x
  simp only [antipode,LinearEquiv.symm_apply_apply,dual_dual,LinearEquiv.apply_symm_apply]

theorem normalized_unique (l : (A) ⟶ 𝟙_ C) (h : IsCointegral a l)
    (e : pairing k (η₀) l = 1) : l = normalized k a p := by
  obtain ⟨x,rfl⟩ := (functions k a p).surjective l
  have v : x = tau k x • dualRegular k p :=
    (eigen_iff k (dimension k p) x).mp (cointegral_mul k a p x h)
  rw [dimension_pair,v,map_smul,volume,smul_eq_mul] at e
  rw [v,map_smul,normalized_eq,eq_inv_of_mul_eq_one_left e]

theorem antipode_eq (x : 𝟙_ C ⟶ (A)) : antipode k a p x = antipodal k a x := by
  apply (naturalAction k a).injective
  apply (pull_injective k)
  apply End.ext
  ext X
  apply (rightAdjointMateEquiv X X).injective
  rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
  change rightAdjointMate ((pullDual k _).asHom.app X) =
    rightAdjointMate ((pullDual k _).asHom.app X)
  rw [pull_mate,pull_mate,naturalAction_app,naturalAction_app,antipode_action,antipodal_action]

/-- The table uses precisely the Fourier transform of Definition 5.8. -/
theorem fourier_eq (n : (G) ≠ 0) (l : (U) ⟶ 𝟙_ (Center C)) (nz : l ≠ 0)
    (e : pairing k (η₀) l.f = 1) :
    fourier k a p n = fourierTransform k a (FusionCategory.isUnimodular k) l nz := by
  have t := normalized_unique k a p l.f ((cointegral_iff a l.f).mpr ⟨l,rfl⟩) e
  apply LinearEquiv.ext
  intro x
  change transform k a p x =
    ((λ_ (A)).inv ≫ antipodal k a x ▷ (A) ≫ (μ₀) ≫ l.f) ≫ 𝟙 _
  rw [transform,CharacterTable.left,antipode_eq,← t,comp_id,assoc,assoc]

end CatLib.FusionCenter.CharacterTable
