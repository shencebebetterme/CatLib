/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:28:03 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ProductClassification
public import CatLib.FusionCategory.Morita.TranslationIsomorphism

/-! # Binary product classes and monoidal maps on the center

Fix a triple of bimodule categories and central transport functors `F,G,H`.
Once a relative product exists and the target is invertible, the set of
products modulo balanced bimodule isomorphism is in bijection with the
monoidal isomorphisms `F ⋙ G ≅ H`. This bijection evaluates a product by its
crossing on each pure tensor `m ⊠ n`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {T U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} [F.Monoidal] {G : Center D ⥤ Center E} [G.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))
    {H : Center C ⥤ Center E} [H.Monoidal]
    (f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E))
    [IsAlgClosed k] [CharZero k] (p : P.HasInverse)

/-- A product computes exactly one monoidal comparison of the three transports. -/
theorem existsUnique_transport (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    (p : P.HasInverse) :
    ∃! v : F ⋙ G ≅ H, v.hom.IsMonoidal ∧ T.Realizes e d f v := by
  obtain ⟨v,hv,a⟩ := T.exists_transport_iso p e d f
  refine ⟨v,⟨hv,a⟩,fun w h => ?_⟩
  exact (h.2.isEquivalent_iff a p).mp ⟨_, .refl T.outer⟩


/-- The product's multiplication isomorphism on central objects. -/
def transportMap (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) : { v : F ⋙ G ≅ H // v.hom.IsMonoidal } :=
  let h := existsUnique_transport e d f T p
  ⟨h.exists.choose,h.exists.choose_spec.1⟩

/-- On pure tensors the computed isomorphism is given by the two central crossings. -/
theorem transportMap_spec (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) : T.Realizes e d f (transportMap e d f p T).val :=
  (existsUnique_transport e d f T p).exists.choose_spec.2

/-- The isomorphism relation for these fixed sources and target. -/
abbrev pairingSetoid (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E) :
    Setoid (BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) :=
  isomorphism C D E M.carrier N.carrier P.carrier k

/-- The isomorphism class of a product determines a monoidal isomorphism. -/
def transportOnClasses : Quotient (pairingSetoid M N P) → { v : F ⋙ G ≅ H // v.hom.IsMonoidal } :=
  Quotient.lift (transportMap e d f p) (fun T U h => Subtype.ext
    (((transportMap_spec e d f p T).isEquivalent_iff (transportMap_spec e d f p U) p).mp h))

/-- On fixed pieces admitting a product, the central isomorphism parametrizes
all products modulo balanced bimodule isomorphism. -/
def transportEquiv (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) : Quotient (pairingSetoid M N P) ≃ { v : F ⋙ G ≅ H // v.hom.IsMonoidal } :=
  Equiv.ofBijective (transportOnClasses e d f p) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ S =>
        induction y using Quotient.inductionOn with
        | _ U =>
          intro h
          exact Quotient.sound (((transportMap_spec e d f p S).isEquivalent_iff
            (transportMap_spec e d f p U) p).mpr (congrArg Subtype.val h))
    · rintro ⟨v,hv⟩
      let := hv
      obtain ⟨U,r⟩ := T.exists_realizing_product e d f v p
      exact ⟨Quotient.mk _ U, Subtype.ext (((transportMap_spec e d f p U).isEquivalent_iff r p).mp
        ⟨_,.refl U.outer⟩)⟩)

/-- Evaluate the classification on any representative. -/
theorem transportEquiv_spec (T U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier) :
    U.Realizes e d f (transportEquiv e d f p T (Quotient.mk _ U)).val :=
  transportMap_spec e d f p U

end CatLib.BimoduleTensorProduct
