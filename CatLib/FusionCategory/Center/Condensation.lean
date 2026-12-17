/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:18:25 +08:00
-/
module

public import CatLib.FusionCategory.ImageDecomposition
public import CatLib.FusionCategory.Dimension.LocalGlobal

/-! # The Drinfeld center of a condensed fusion category

For the relative tensor using the positive left action, multiplication of central induction
and the local embedding gives `Cʳᵉᵛ ⊠ C_A⁰ ≌ Z(C_A⁺)`. Reversing the input crossing gives
the negative relative tensor convention of Davydov–Müger–Nikshych–Ostrik, Corollary 3.30.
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

/-- For any Deligne model, `X ⊠ M ↦ Ind(X) ⊗ J(M)` gives the braided equivalence
`Cʳᵉᵛ ⊠ C_A⁰ ≌ Z(C_A⁺)`. The first factor carries the reverse crossing because `⊗₊`
uses the left action `ρ_N ∘ c_{A,N}`. -/
def centerFactorization :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := braidedFusion k A h
    ∀ T : DeligneTensorProduct.{u,u+1} k C (LocalModules A) P,
      let H := (induction A).prod (centerEmbedding A) ⋙ tensor (Center (RightModules A))
      letI := reverseBraiding C
      BraidedTensorFactorization T.tensor.obj H := by
  letI := h.1.1
  letI := RightModules.rigid k A h.1.2
  letI := RightModules.fusion k A h
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  letI := FusionCategory.center k (RightModules A)
  letI := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  intro T
  let F := induction A
  let G := centerEmbedding A
  let ff := inductionFullyFaithful k A nd h.2
  let gg := centerEmbeddingFullyFaithful A
  have test := local_essImage_iff A
  have nr := nondegenerate_reverse nd
  let br := inductionBraided A
  letI : F.Additive := inductionAdditive k A
  letI : F.Linear k := inductionLinear k A
  letI : G.Additive := centerEmbeddingAdditive k A
  letI : G.Linear k := centerEmbeddingLinear k A
  letI : G.Braided := centerEmbeddingBraided A
  letI := reverseBraiding C
  letI := BraidedFusionCategory.ofExisting k C
  letI : F.Braided := br
  exact FusionImage.factorization k F G ff gg test nr T

end CatLib.CentralCondensation
