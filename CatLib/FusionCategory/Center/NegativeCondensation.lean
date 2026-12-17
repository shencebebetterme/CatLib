/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:26:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.Condensation
public import CatLib.TensorCategory.Condensation.ReverseLocal

/-! # Center decomposition in the negative tensor convention

For a connected étale algebra in nondegenerate `C`, the two canonical braided functors
give `C ⊠ (C_A⁰)ʳᵉᵛ ≌ Z(C_A,⊗₋)`. The local category in this formula is the original
one with its original relative products and reversed braiding. See DMNO, Corollary 3.30.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory Limits FusionCenter LocalModules
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
  {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]

/-- The canonical braided equivalence `C ⊠ (C_A⁰)ʳᵉᵛ ≌ Z(C_A,⊗₋)`, sending
`X ⊠ M` to the tensor product of the free central lift of `X` and the local lift of `M`. -/
def negativeCenterFactorization :
    letI := h.1.1
    letI := braidedFusion k A h
    ∀ T : DeligneTensorProduct.{u,u+1} k C (LocalModules A) P,
      let H := (reverseEquivalence A).functor
      let pMon := inferInstanceAs (MonoidalCategory (C × LocalModules A))
      let pBr : BraidedCategory (C × LocalModules A) :=
        @productBraiding C (LocalModules A) _ _ _ _ _ (reverseBraiding (LocalModules A))
      let comm := RightModules.commutative_reverse A
      letI := reverseBraiding C
      letI := comm
      letI := RightModules.rigid k A h.1.2
      let pair := (induction A).prod (H ⋙ centerEmbedding A) ⋙ tensor (Center (RightModules A))
      @BraidedTensorFactorization _ _ _ _ _ _ pMon pBr _ _ T.tensor.obj pair := by
  letI := h.1.1
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  intro T
  let e := reverseEquivalence A
  let cFusion := BraidedFusionCategory.ofExisting k C
  let d := reverseBraiding (LocalModules A)
  let dFusion := letI := d; BraidedFusionCategory.ofExisting k (LocalModules A)
  let mPos : MonoidalCategory (LocalModules A) := inferInstance
  let mNeg := negativeLocalMonoidal A
  let dNeg := negativeLocalBraiding A
  let hb := reverseEquivalenceBraided A
  let comm := RightModules.commutative_reverse A
  let nr := nondegenerate_reverse nd
  letI := reverseBraiding C
  letI := comm
  let h' : IsConnectedEtaleAlgebraObject k A := ⟨⟨comm,h.1.2⟩,h.2⟩
  letI := RightModules.rigid k A h.1.2
  letI := RightModules.fusion k A h'
  letI := braidedFusion k A h'
  letI := FusionCategory.center k (RightModules A)
  letI ambient := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let F := induction A
  let G := centerEmbedding A
  let J := e.functor ⋙ G
  let ff := inductionFullyFaithful k A nr h.2
  let gg := e.fullyFaithfulFunctor.comp (centerEmbeddingFullyFaithful A)
  have test (W : Center (RightModules A)) : J.essImage W ↔ ∀ X, Centralizes (F.obj X) W :=
    Functor.essImage_comp_apply_of_essSurj.trans (local_essImage_iff A W)
  let br := inductionBraided A
  letI fa : F.Additive := inductionAdditive k A
  let fl : F.Linear k := inductionLinear k A
  letI ja : J.Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let jl : J.Linear k := ⟨fun _ _ => Center.ext _ _ rfl⟩
  let gb := centerEmbeddingBraided A
  let jb := @Functor.Braided.instComp _ _ mPos d _ _ mNeg dNeg _ _ _ _ e.functor G hb gb
  exact @FusionImage.factorization k _ _ _ _ _ _ _ _ cFusion dFusion ambient
    F fa fl br J ja jl jb _ ff gg test nd P _ _ _ T

end CatLib.CentralCondensation
