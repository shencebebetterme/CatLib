module

public import CatLib.TQFT.Blocks
public import CatLib.CategoryTheory.Linear.SchurIso

/-!
# Changing the representatives of the handle object

The handle in Bakalov–Kirillov, *Lectures on Tensor Categories and Modular
Functors*, Corollary 5.5.4, is a sum of `Xᵢ ⊗ Xᵢᘁ` over simple classes.
An isomorphism `u : X ≅ Y` acts on a summand by `u ⊗ (u⁻¹)ᘁ`. On split
simple objects its scalar ambiguity cancels between the two factors.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.ModularFunctor

variable {C : Type*} [Category* C]

section Summands
variable [MonoidalCategory C] [RightRigidCategory C] {X Y Z : C}

/-- Change both legs of a handle by `u ⊗ (u⁻¹)ᘁ`. -/
def handleSummandIso (u : X ≅ Y) : X ⊗ Xᘁ ≅ Y ⊗ Yᘁ :=
  u ⊗ᵢ (dualIso u).symm

@[simp] theorem handleSummandIso_refl (X : C) :
    handleSummandIso (Iso.refl X) = Iso.refl _ := by
  apply Iso.ext
  simp [handleSummandIso, dualIso, rightAdjointMate_id]

theorem handleSummandIso_trans (u : X ≅ Y) (v : Y ≅ Z) :
    handleSummandIso (u ≪≫ v) = handleSummandIso u ≪≫ handleSummandIso v := by
  apply Iso.ext
  simp [handleSummandIso, dualIso, comp_rightAdjointMate, tensorHom_comp_tensorHom]

/-- The coevaluation vector is preserved by changes of representatives. -/
@[reassoc (attr := simp)] theorem coevaluation_handleSummandIso (u : X ≅ Y) :
    η_ X Xᘁ ≫ (handleSummandIso u).hom = η_ Y Yᘁ := by
  change η_ X Xᘁ ≫ (u.hom ⊗ₘ rightAdjointMate u.inv) = _
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← coevaluation_comp_rightAdjointMate,
    Category.assoc, ← whiskerLeft_comp, ← comp_rightAdjointMate, u.inv_hom_id, rightAdjointMate_id]
  simp

end Summands

variable {I J K : Type*}

section Biproducts
variable [HasZeroMorphisms C] [MonoidalCategory C] [RightRigidCategory C]
    (V : I → C) (W : J → C) (U : K → C)
    [HasBiproduct fun i => V i ⊗ (V i)ᘁ] [HasBiproduct fun j => W j ⊗ (W j)ᘁ]
    [HasBiproduct fun t => U t ⊗ (U t)ᘁ]
    (e : I ≃ J) (u : ∀ i, V i ≅ W (e i))

/-- Simultaneously reindex and transport a handle. The only biproducts
needed are the two displayed in the statement. -/
def handleBiproductIso :
    (⨁ fun i => V i ⊗ (V i)ᘁ) ≅ ⨁ fun j => W j ⊗ (W j)ᘁ :=
  biproduct.whiskerEquiv e (fun i => (handleSummandIso (u i)).symm)

@[reassoc (attr := simp)] theorem ι_handleBiproductIso_hom (i : I) :
    biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i ≫ (handleBiproductIso V W e u).hom =
      (handleSummandIso (u i)).hom ≫ biproduct.ι (fun j => W j ⊗ (W j)ᘁ) (e i) := by
  simp only [handleBiproductIso, biproduct.whiskerEquiv_hom, biproduct.ι_desc, Iso.symm_inv]

@[reassoc (attr := simp)] theorem handleBiproductIso_inv_π (i : I) :
    (handleBiproductIso V W e u).inv ≫ biproduct.π _ i =
      biproduct.π _ (e i) ≫ (handleSummandIso (u i)).inv := by
  rw [handleBiproductIso, biproduct.whiskerEquiv_inv_eq_lift, biproduct.lift_π]
  rfl

@[reassoc (attr := simp)] theorem ι_handleBiproductIso_inv (i : I) :
    biproduct.ι (fun j => W j ⊗ (W j)ᘁ) (e i) ≫ (handleBiproductIso V W e u).inv =
      (handleSummandIso (u i)).inv ≫ biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i := by
  apply (cancel_mono (handleBiproductIso V W e u).hom).mp
  simp

@[reassoc (attr := simp)] theorem handleBiproductIso_hom_π (i : I) :
    (handleBiproductIso V W e u).hom ≫ biproduct.π _ (e i) =
      biproduct.π _ i ≫ (handleSummandIso (u i)).hom := by
  apply (cancel_epi (handleBiproductIso V W e u).inv).mp
  simp

/-- The only possibly nonzero matrix entry in row `i` is transport to channel `e i`. -/
theorem handleBiproductIso_component (i : I) :
    biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i ≫ (handleBiproductIso V W e u).hom ≫
      biproduct.π (fun j => W j ⊗ (W j)ᘁ) (e i) =
      (u i).hom ⊗ₘ rightAdjointMate (u i).inv := by
  rw [ι_handleBiproductIso_hom_assoc, biproduct.ι_π_self, Category.comp_id]
  rfl

/-- No mixing occurs between differently indexed channels. -/
theorem handleBiproductIso_component_eq_zero (i : I) (j : J) (h : e i ≠ j) :
    biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i ≫ (handleBiproductIso V W e u).hom ≫
      biproduct.π (fun j => W j ⊗ (W j)ᘁ) j = 0 := by
  rw [ι_handleBiproductIso_hom_assoc, biproduct.ι_π_ne _ h, comp_zero]

/-- A cup in channel `i` goes to the cup in channel `e i`. -/
@[reassoc] theorem cup_handleBiproductIso (i : I) :
    (η_ (V i) (V i)ᘁ ≫ biproduct.ι (fun j => V j ⊗ (V j)ᘁ) i) ≫ (handleBiproductIso V W e u).hom =
      η_ (W (e i)) (W (e i))ᘁ ≫ biproduct.ι (fun j => W j ⊗ (W j)ᘁ) (e i) := by
  simp

@[simp] theorem handleBiproductIso_refl :
    handleBiproductIso V V (Equiv.refl I) (fun i => Iso.refl (V i)) = Iso.refl _ := by
  apply Iso.ext
  apply biproduct.hom_ext'
  intro i
  rw [ι_handleBiproductIso_hom V V (Equiv.refl I) (fun i => Iso.refl (V i))]
  simp
  exact Category.id_comp _

/-- Changing representatives twice is transport by the composite. -/
theorem handleBiproductIso_trans (f : J ≃ K) (v : ∀ j, W j ≅ U (f j)) :
    handleBiproductIso V U (e.trans f) (fun i => u i ≪≫ v (e i)) =
      handleBiproductIso V W e u ≪≫ handleBiproductIso W U f v := by
  apply Iso.ext
  apply biproduct.hom_ext'
  intro i
  rw [ι_handleBiproductIso_hom V U (e.trans f) (fun i => u i ≪≫ v (e i))]
  simp [handleSummandIso_trans]
  exact Category.assoc _ _ _

end Biproducts

section Finite
variable [HasZeroMorphisms C] [HasFiniteBiproducts C] [MonoidalCategory C] [RigidCategory C]
    [Fintype I] [Fintype J] (V : I → C) (W : J → C) (e : I ≃ J) (u : ∀ i, V i ≅ W (e i))

/-- The finite handle `H(V) ≅ H(W)` for a change of representatives and labels. -/
abbrev handleIso : handleObject V ≅ handleObject W :=
  handleBiproductIso V W e u

end Finite

section Independence

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For `End(X) = k`, the transport `X ⊗ Xᘁ ≅ Y ⊗ Yᘁ` is independent of the
choice of `X ≅ Y`. The inverse dual cancels the change of scalar. -/
theorem handleSummandIso_eq {X Y : C} (h : Function.Bijective (algebraMap k (End X)))
    (u v : X ≅ Y) : handleSummandIso u = handleSummandIso v := by
  obtain ⟨r, hr⟩ := exists_unit_smul_iso h u v
  have hi : v.inv = (r : k) • u.inv := by
    apply (cancel_epi v.hom).mp
    rw [Linear.comp_smul, ← Linear.smul_comp, ← hr, Iso.hom_inv_id, Iso.hom_inv_id]
  have hm : rightAdjointMate ((r : k) • u.inv) = (r : k) • rightAdjointMate u.inv := by
    simp [rightAdjointMate]
  apply Iso.ext
  change (u.hom ⊗ₘ rightAdjointMate u.inv) = (v.hom ⊗ₘ rightAdjointMate v.inv)
  rw [hr, hi, hm, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul, Linear.smul_comp]

/-- A family of split Schur objects gives the same handle comparison for
any two choices of the component isomorphisms over a fixed reindexing. -/
theorem handleBiproductIso_eq (V : I → C) (W : J → C)
    [HasBiproduct fun i => V i ⊗ (V i)ᘁ] [HasBiproduct fun j => W j ⊗ (W j)ᘁ]
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i))))
    (e : I ≃ J) (u v : ∀ i, V i ≅ W (e i)) :
    handleBiproductIso V W e u = handleBiproductIso V W e v := by
  apply Iso.ext
  apply biproduct.hom_ext'
  intro i
  rw [ι_handleBiproductIso_hom, ι_handleBiproductIso_hom, handleSummandIso_eq (hV i) (u i) (v i)]

end Independence

section Canonical

variable (k : Type*) [Field k] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Fintype I] (V : I → C)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Compare any choice of simple representatives indexed by `I` with the
canonical handle indexed by `SimpleClass C`. -/
abbrev handleToCanonical (e : I ≃ SimpleClass C) (u : ∀ i, V i ≅ (e i).rep) :
    handleObject V ≅ handle k C :=
  handleIso V SimpleClass.rep e u

/-- In a split fusion category both the indexing equivalence and the chosen
isomorphisms lead to a single comparison with the canonical handle. -/
theorem handleToCanonical_eq (split : IsSplit k C) (e f : I ≃ SimpleClass C)
    (u : ∀ i, V i ≅ (e i).rep) (v : ∀ i, V i ≅ (f i).rep) :
    handleToCanonical k V e u = handleToCanonical k V f v := by
  have ef : e = f := by
    apply Equiv.ext
    intro i
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨(u i).symm ≪≫ v i⟩
  subst f
  exact handleBiproductIso_eq V SimpleClass.rep
    (k := k) (fun i => @split (V i) (Simple.of_iso (u i))) e u v

end Canonical
end CatLib.ModularFunctor
