import CatLib.TQFT.HandleChoices

/-! # Handle transport on actual biproducts and canonical handles -/

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.ModularFunctor
variable {C : Type*} [Category* C] {I J : Type*}

section General
variable [HasZeroMorphisms C] [MonoidalCategory C] [RightRigidCategory C]
    (V : I → C) (W : J → C)
    [HasBiproduct fun i => V i ⊗ (V i)ᘁ] [HasBiproduct fun j => W j ⊗ (W j)ᘁ]
    (e : I ≃ J) (u : ∀ i, V i ≅ W (e i))

example (i : I) (j : J) (ne : e i ≠ j) :
    biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i ≫ (handleBiproductIso V W e u).hom ≫
      biproduct.π (fun j => W j ⊗ (W j)ᘁ) j = 0 :=
  handleBiproductIso_component_eq_zero V W e u i j ne

example (i : I) :
    (η_ (V i) (V i)ᘁ ≫ biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i) ≫ (handleBiproductIso V W e u).hom =
      η_ (W (e i)) (W (e i))ᘁ ≫ biproduct.ι (fun j => W j ⊗ (W j)ᘁ) (e i) :=
  cup_handleBiproductIso V W e u i

end General

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Fintype I] (V : I → C)
attribute [local instance] Abelian.hasFiniteBiproducts

example (e f : I ≃ SimpleClass C) (u : ∀ i, V i ≅ (e i).rep) (v : ∀ i, V i ≅ (f i).rep) :
    handleToCanonical k V e u = handleToCanonical k V f v :=
  handleToCanonical_eq k V (split_of_isAlgClosed C k) e f u v

end Fusion

#print axioms handleSummandIso
#print axioms handleSummandIso_refl
#print axioms handleSummandIso_trans
#print axioms coevaluation_handleSummandIso
#print axioms handleBiproductIso
#print axioms ι_handleBiproductIso_hom
#print axioms ι_handleBiproductIso_inv
#print axioms handleBiproductIso_hom_π
#print axioms handleBiproductIso_inv_π
#print axioms handleBiproductIso_component
#print axioms handleBiproductIso_component_eq_zero
#print axioms cup_handleBiproductIso
#print axioms handleBiproductIso_refl
#print axioms handleBiproductIso_trans
#print axioms handleIso
#print axioms handleSummandIso_eq
#print axioms handleBiproductIso_eq
#print axioms handleToCanonical
#print axioms handleToCanonical_eq
