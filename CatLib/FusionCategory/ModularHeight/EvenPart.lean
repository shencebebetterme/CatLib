/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:27:59 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.OddModule
public import CatLib.FusionCategory.ModularHeight.NegativeDimension

/-! # The even and odd parts of a connected étale algebra

In the nontrivial case the twist-free algebra has half the original
FP dimension. Its spherical module category contains the odd part as an
invertible object of pivotal dimension minus one.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits MonObj FusionCenter CentralCondensation
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {A B : C} [MonObj A] [MonObj B] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (hB : IsConnectedEtaleAlgebraObject ℂ B)
    (r : RibbonStructure C) (i : B ⟶ A) [IsMonHom i] (q : A ⟶ B) (hi : i ≫ q = 𝟙 B)
    (hq : q ≫ i = average (r.θ.hom.app A)) (fix : i ≫ r.θ.hom.app A = i)
    (lin : A ◁ i ≫ μ[A] ≫ q = q ▷ B ≫ μ[B]) (hne : r.θ.hom.app A ≠ 𝟙 A)

include h hi hq fix lin hne in
theorem exists_central_odd :
    letI := RightModules.negativeFusion ℂ B hB
    let M := RightModules.ofAction ((RightModuleObject.regular A).restrict i)
    ∃ W : Center (RightModules B), r.θ.hom.app W.1.A = -𝟙 _ ∧ Nonempty (M ≅ (𝟙_ _) ⊞ W.1) ∧
      Nonempty (W.1 ⊗ W.1 ≅ 𝟙_ _) ∧ (W.2.β W.1).hom = 𝟙 _ ∧
      Centralizes ((lift B hB).obj W.1.A) W ∧ fusionFPDim ℂ A = fusionFPDim ℂ B * 2 := by
  let := h.1.1
  let := hB.1.1
  let t : 𝟭 C ⟶ 𝟭 C := r.θ.hom
  have mult := r.toBraidingTwist.mul_hom A
  let cA := RightModules.commutative_reverse A
  let cB := RightModules.commutative_reverse B
  let := reverseBraiding C
  let := cA
  let := cB
  have hA' : IsConnectedEtaleAlgebraObject ℂ A := ⟨⟨cA, h.1.2⟩, h.2⟩
  have hB' : IsConnectedEtaleAlgebraObject ℂ B := ⟨⟨cB, hB.1.2⟩, hB.2⟩
  let := RightModules.rigid ℂ B hB'.1.2
  let := RightModules.fusion ℂ B hB'
  let := LocalModules.braidedFusion ℂ B hB'
  let := (LocalModules.braidedFusion ℂ B hB').rigid
  obtain ⟨N,j,hj,ja,⟨e⟩,⟨sq⟩,br,dim⟩ :=
    exists_local_odd hA' hB' i q hi lin (t.app A) mult hne fix hq
  let I := (IsLocalModule B).ι
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts I
  let W := (LocalModules.centerEmbedding B).obj N
  refine ⟨W,?_,⟨I.mapIso e ≪≫ I.mapBiprod _ _⟩,⟨I.mapIso sq⟩,?_,
    induction_centralizes_local B N.obj.A N,dim⟩
  · change t.app N.obj.A = -𝟙 N.obj.A
    apply (cancel_mono j).mp
    exact (t.naturality j).symm.trans
      (ja.trans (by erw [Preadditive.neg_comp, Category.id_comp]))
  · exact congrArg I.map br

end

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)

theorem retract :
    letI := RightModules.negativeFusion ℂ A h
    ∀ N : RightModules A, Nonempty (Retract N ((lift A h).obj N.A).1) := by
  let := h.1.1
  let comm := RightModules.commutative_reverse A
  let := reverseBraiding C
  let := comm
  intro N
  let i := (RightModules.nonempty_freeRetract h.1.2 N).some
  exact ⟨i.trans (Retract.ofIso ((inductionForgetIso A).symm.app N.A))⟩

include h nd in
theorem exists_even (hne : r.θ.hom.app A ≠ 𝟙 A) :
    ∃ (B : C) (_ : MonObj B) (i : B ⟶ A) (_ : IsMonHom i)
      (hB : IsConnectedEtaleAlgebraObject ℂ B),
      r.θ.hom.app B = 𝟙 B ∧
      (∃ q : A ⟶ B, i ≫ q = 𝟙 B ∧ q ≫ i = average (r.θ.hom.app A)) ∧
      (letI := LocalModules.braidedFusion ℂ B hB
       letI := (LocalModules.braidedFusion ℂ B hB).rigid
       IsLagrangianAlgebra ℂ A → fusionGlobalFPDim (C := LocalModules B) ℂ = 4) ∧
      (letI := RightModules.negativeFusion ℂ B hB
       let M := RightModules.ofAction ((RightModuleObject.regular A).restrict i)
       ∃ (N : RightModules B) (p : PivotalStructure (RightModules B)),
         p.IsSpherical ∧ PivotalDescent.Induces (lift B hB) r.toBraidingTwist p ∧
         pivotalDimension ℂ p N = -1 ∧ Nonempty (N ⊗ N ≅ 𝟙_ _) ∧
         Nonempty (M ≅ (𝟙_ _) ⊞ N) ∧ r.θ.hom.app N.A = -𝟙 _) := by
  obtain ⟨B,b,i,hi,hB,ht,q,iq,qi,fix,lin⟩ := exists_fixed h r hne
  let := RightModules.negativeFusion ℂ B hB
  obtain ⟨W,odd,e,sq,self,cen,dim⟩ := exists_central_odd h hB r i q iq qi fix lin hne
  refine ⟨B,b,i,hi,hB,ht,⟨q,iq,qi⟩,?_,?_⟩
  · let := LocalModules.braidedFusion ℂ B hB
    let := (LocalModules.braidedFusion ℂ B hB).rigid
    intro lag
    have pos := fusionFPDim_pos_of_nonzero ℂ B (by
      intro z
      let : Subsingleton (𝟙_ C ⟶ B) := ⟨fun f g => z.eq_of_tgt f g⟩
      exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := ℂ)).symm.trans hB.2))
    rw [LocalModules.globalFPDim ℂ B hB nd, ← lag.2, dim, div_eq_iff (pow_ne_zero 2 pos.ne')]
    ring
  · obtain ⟨p,hs,hp⟩ := spherical B hB r nd ht
    refine ⟨W.1,p,hs,hp,?_,sq,e,odd⟩
    let := FusionCategory.simpleUnit (C := RightModules B) ℂ
    have inv : IsTensorInvertible W.1 := ⟨W.1,sq,sq⟩
    let := inv.simple
    let F := lift B hB
    let : F.Additive := additive B hB
    apply dimension_component p (F.obj W.1.A) W cen self _ (retract B hB W.1).some
    erw [← hp W.1.A, odd, F.map_neg, F.map_id]
    change (-𝟙 _) ≫ _ = _
    rw [Preadditive.neg_comp, Category.id_comp]

end
end CatLib.ModularHeight
