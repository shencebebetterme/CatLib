/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:53:03 +08:00
-/
module

public import CatLib.FusionCategory.Witt.NegativeProduct
public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.TensorCategory.CentralAlgebra.Dimension

/-! # Complete anisotropy of a product from its central lifts

A nontrivial condensation of a product of anisotropic categories forces
the two images in the category of modules to share a nonunit simple.
The argument works inside an arbitrary product witness.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k}

section
variable {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

omit [IsAlgClosed k] [CharZero k] in
theorem units_of_pair (F : X.C ⥤ B) [F.Monoidal] [F.Additive] [F.Linear k]
    (G : Y.C ⥤ B) [G.Monoidal] [G.Additive] [G.Linear k]
    (ff : F.FullyFaithful) (gg : G.FullyFaithful)
    (only : ∀ V W, Simple V → Simple W → (F.obj V ≅ G.obj W) → Nonempty (V ≅ 𝟙_ X.C))
    (V : X.C) [Simple V] (W : Y.C) [Simple W]
    (f : F.obj V ⊗ G.obj W ⟶ 𝟙_ B) (ne : f ≠ 0) :
    Nonempty (V ≅ 𝟙_ X.C) ∧ Nonempty (W ≅ 𝟙_ Y.C) := by
  let := simple_rightDual k W
  let := FusionImage.simple k F ff V
  let := FusionImage.simple k G gg W
  let := FusionImage.simple k G gg (Wᘁ)
  let := mapExactPairing G W (Wᘁ)
  let e := tensorRightHomEquiv (F.obj V) (G.obj W) (G.obj (Wᘁ)) (𝟙_ B)
  have n : e f ≫ (λ_ _).hom ≠ 0 := by
    intro h
    apply ne
    apply e.injective
    rw [show e 0 = 0 by simp [e,tensorRightHomEquiv]]
    exact (cancel_mono (λ_ _).hom).mp (h.trans Limits.zero_comp.symm)
  let := isIso_of_hom_simple n
  obtain ⟨t⟩ := only V (Wᘁ) inferInstance inferInstance (asIso (e f ≫ (λ_ _).hom))
  let i : G.obj W ≅ F.obj V ⊗ G.obj W :=
    (λ_ _).symm ≪≫ tensorIso (Functor.Monoidal.εIso F ≪≫ F.mapIso t.symm) (Iso.refl _)
  have m : i.hom ≫ f ≠ 0 := fun h =>
    ne ((cancel_epi i.hom).mp (h.trans Limits.comp_zero.symm))
  let : Simple (𝟙_ B) := FusionCategory.simpleUnit k
  let := isIso_of_hom_simple m
  exact ⟨⟨t⟩,⟨gg.preimageIso (asIso (i.hom ≫ f) ≪≫ Functor.Monoidal.εIso G)⟩⟩

/-- A tensor functor out of a product is fully faithful when this holds
on each factor and the images have only the unit simple in common. -/
def fullyFaithful_of_disjoint (p : Product X Y Z) (T : Z.C ⥤ B)
    [T.Monoidal] [T.Additive] [T.Linear k]
    (ff : (p.F ⋙ T).FullyFaithful) (gg : (p.G ⋙ T).FullyFaithful)
    (only : ∀ V W, Simple V → Simple W →
      (T.obj (p.F.obj V) ≅ T.obj (p.G.obj W)) → Nonempty (V ≅ 𝟙_ X.C)) :
    T.FullyFaithful := by
  let := AdmitsFusion.ofExisting k Z.C
  let := AdmitsFusion.ofExisting k B
  let := faithful_of_fusionTensorFunctor k T
  suffices T.Full from Functor.FullyFaithful.ofFullyFaithful _
  refine TensorCategory.full_of_forall_hom_unit_eq_zero k T fun A hA f hf => ?_
  obtain ⟨l,⟨a⟩⟩ := SimpleClass.exists_iso_rep A hA
  obtain ⟨⟨i,j⟩,rfl⟩ := p.simplePairs.1.surjective l
  let b := a ≪≫ p.simplePairs.2 i j
  let c := Functor.Monoidal.μIso T (p.F.obj i.rep) (p.G.obj j.rep) ≪≫ T.mapIso b.symm
  obtain ⟨⟨r⟩,⟨s⟩⟩ := units_of_pair (X:=X) (Y:=Y) (p.F ⋙ T) (p.G ⋙ T) ff gg only
    i.rep j.rep (c.hom ≫ f) (fun h => hf ((cancel_epi c.hom).mp (h.trans Limits.comp_zero.symm)))
  exact ⟨b ≪≫ tensorIso (p.F.mapIso r ≪≫ (Functor.Monoidal.εIso p.F).symm)
    (p.G.mapIso s ≪≫ (Functor.Monoidal.εIso p.G).symm) ≪≫ λ_ _⟩

private theorem dimension_le (p : Product X Y (center k B))
    (ff : (p.F ⋙ Center.forget B).FullyFaithful) :
    fusionGlobalFPDim (C:=X.C) k ≤ fusionGlobalFPDim (C:=Y.C) k := by
  let F : X.C ⥤ Center B := p.F
  let : F.Braided := p.brF
  let : F.Additive := p.addF
  let : F.Linear k := p.linF
  have le := FusionImage.globalFPDim_le (k:=k) (F ⋙ Center.forget B) ff
  have prod := p.globalFPDim.trans (globalFPDim_center (C:=B) k)
  have pos := one_le_fusionGlobalFPDim k X.C
  apply le_of_mul_le_mul_left _ (show 0 < fusionGlobalFPDim (C:=X.C) k by linarith)
  rw [prod,← sq]
  exact pow_le_pow_left₀ (by linarith) le _

end

/-- If two anisotropic categories admit no nonunit common simple after
forgetting any pair of mutually centralizing lifts, their product is
completely anisotropic. -/
theorem anisotropic_of_disjoint (p : Product X Y Z)
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C)
    (only : ∀ {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
      (F : X.C ⥤ Center B) [F.Braided] [F.Additive] [F.Linear k]
      (G : Y.C ⥤ Center B) [G.Braided] [G.Additive] [G.Linear k],
      (F ⋙ Center.forget B).FullyFaithful → (G ⋙ Center.forget B).FullyFaithful →
      (∀ V W, Centralizes (F.obj V) (G.obj W)) →
      ∀ V W, Simple V → Simple W →
        ((F.obj V).1 ≅ (G.obj W).1) → Nonempty (V ≅ 𝟙_ X.C)) :
    IsCompletelyAnisotropic k Z.C := by
  intro A m ha
  by_contra proper
  let := RightModules.negativeFusion k A ha
  let := (RightModules.negativeFusion k A ha).rigid
  let q := Z.negativeProduct A ha
  let T : Z.C ⥤ Center (RightModules A) := q.F
  let : T.Additive := q.addF
  let : T.Linear k := q.linF
  let : T.Braided := q.brF
  let : T.Faithful := q.ff.faithful
  let F := p.F ⋙ T
  let G := p.G ⋙ T
  let ff := TensorFunctor.fullyFaithfulOfAnisotropic k F hx
  let gg := TensorFunctor.fullyFaithfulOfAnisotropic k G hy
  have cen : ∀ V W, Centralizes (F.obj V) (G.obj W) := fun V W =>
    (centralizes_map_iff T _ _).mpr ((p.centralizer _).mp (p.G.obj_mem_essImage W) V)
  let t := p.fullyFaithful_of_disjoint (T ⋙ Center.forget _) ff gg (only F G ff gg cen)
  have le := dimension_le q t
  have low := LocalModules.four_mul_globalFPDim_le k A ha Z.nd proper
  have pos := one_le_fusionGlobalFPDim k Z.C
  have absurd : ∀ x y : ℝ, x ≤ y → 4 * y ≤ x → 1 ≤ x → False := by
    intros
    linarith
  exact absurd _ _ le low pos

end CatLib.Witt.Product
