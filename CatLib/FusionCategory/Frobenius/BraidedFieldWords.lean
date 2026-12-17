/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:04:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidedFieldForm
public import CatLib.FusionCategory.Frobenius.DiskMap
public import CatLib.FusionCategory.Frobenius.BlockInduction
public import CatLib.FusionCategory.Finiteness.FieldBraiding

/-! # Realizing all colored words in a single braided form

The comparison does not require the chosen palette to consist of simples.
Induction on crossings between matching colorings shows that the Hom
base-change isomorphism intertwines every color-preserving braid.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid DiskMap
open Functor.Monoidal
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

section Transport
variable {I B C : Type*} [Category* B] [Category* C]
    [MonoidalCategory B] [MonoidalCategory C] [BraidedCategory B] [BraidedCategory C]
    {J : B ⥤ C} [J.Braided] {A : I → C} {F : I → B}
    (u : ∀ i, A i ≅ J.obj (F i))

/-- Compare a tensor word with the image of the word of the chosen lifts. -/
def wordIso : {n : ℕ} → (w : Fin n → I) → word A w ≅ J.obj (word F w)
  | 0, _ => εIso J
  | _+1, w => combine (wordIso (w ∘ Fin.succ)) (u (w 0))

variable [HasZeroMorphisms B] [HasZeroMorphisms C] [HasBiproduct A] [HasBiproduct F]
    {n : ℕ} {w z : Fin n → I}

theorem block_square (b : GroupOn n) (h : z ∘ endpointPerm n b = w) :
    Square (wordIso u w) (wordIso u z) (block F w z b) (block A w z b) := by
  refine block_induction (fun w z b => Square (wordIso u w) (wordIso u z)
    (block F w z b) (block A w z b)) ?_ ?_ ?_ ?_ ?_ b h
  · intro m t
    simp only [block,move,map_one,Aut.one_asIso,Iso.refl_hom,Category.id_comp,incl_proj]
    exact identity _
  · intro m t i j
    rw [block_zero A,block_zero F]
    let e := wordIso u t
    have mid := (identity e).tensor (swap (u i) (u j))
    rw [id_tensorHom,id_tensorHom] at mid
    exact (DiskMap.associate e (u i) (u j)).comp (mid.comp
      ((DiskMap.associate e (u j) (u i)).symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)))
  · intro m t s i k ih
    rw [block_succ A,block_succ F]
    have ht := ih.tensor (identity (u i))
    rw [tensorHom_id,tensorHom_id] at ht
    exact ht
  · intro m t y s c d hd _ ih jh
    rw [block_mul F _ _ _ c d hd,block_mul A t y s c d hd]
    exact ih.comp jh
  · intro m t s d hd ih
    apply ih.symm
    · exact block_inverse F hd
    · rw [← block_mul A s t s d d⁻¹ (matching_inverse hd),mul_inv_cancel]
      simp [block,move]

theorem wordIso_intertwines (b : stabilizer w) :
    (wordIso u w).hom ≫ J.map (coloredMove F w b) =
      coloredMove A w b ≫ (wordIso u w).hom :=
  block_square u b.val b.property

end Transport

/-- Split braided form with an actual strong braided functor realizing
extension of each Hom space, essentially surjective on objects. -/
structure SplitBraidedForm (K : IntermediateField ℚ ℂ) (C : Type 1)
    [Category.{0} C] [BraidedFusionCategory ℂ C] where
  B : Type 1
  [category : Category.{0} B]
  [fusion : BraidedFusionCategory K B]
  split : IsSplit K B
  J : B ⥤ C
  [additive : J.Additive]
  [braided : J.Braided]
  extension : IsScalarExtension K J

attribute [instance] SplitBraidedForm.category SplitBraidedForm.fusion
  SplitBraidedForm.additive SplitBraidedForm.braided

namespace SplitBraidedForm
variable {K : IntermediateField ℚ ℂ} {C : Type 1} [Category.{0} C]
    [BraidedFusionCategory ℂ C] (M : SplitBraidedForm K C) {I : Type*}
    {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C)

/-- The Hom space of a word in the split form realizes the prescribed
complex action, with no rank or semisimplicity assumption on the action. -/
theorem equivariant_baseChange (F : I → M.B) [HasBiproduct F] (T : M.B)
    (u : ∀ i, A i ≅ M.J.obj (F i)) (t : S ≅ M.J.obj T) :
    ∃ e : ℂ ⊗[K] (T ⟶ word F w) ≃ₗ[ℂ] (S ⟶ word A w),
      ∀ b x, e ((multiplicityAction w K F T b).baseChange ℂ x) =
        multiplicityAction w ℂ A S b (e x) := by
  obtain ⟨E,hE⟩ := M.extension.hom T (word F w)
  let e := E ≪≫ₗ Linear.homCongr ℂ t.symm (wordIso u w).symm
  refine ⟨e,?_⟩
  intro b x
  have app (v : T ⟶ word F w) :
      e (1 ⊗ₜ[K] v) = t.hom ≫ M.J.map v ≫ (wordIso u w).inv := by
    change (t.hom ≫ E _) ≫ _ = _
    rw [hE, Category.assoc, Iso.symm_hom]
  have comm (v : T ⟶ word F w) :
      e (1 ⊗ₜ[K] (multiplicityAction w K F T b v)) =
        multiplicityAction w ℂ A S b (e (1 ⊗ₜ[K] v)) := by
    rw [app,app]
    change t.hom ≫ M.J.map (v ≫ coloredMove F w b) ≫ _ = (_ ≫ _ ≫ _) ≫ coloredMove A w b
    apply (cancel_mono (wordIso u w).hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Category.assoc,Category.assoc,Category.assoc,← wordIso_intertwines u b,
      Iso.inv_hom_id_assoc,Functor.map_comp]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z v =>
    rw [show z ⊗ₜ[K] v = z • (1 ⊗ₜ[K] v) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    simp only [map_smul, LinearMap.baseChange_tmul, comm]

/-- The original multiplicity representation is defined over the field of the split form. -/
theorem realization (F : I → M.B) [HasBiproduct F] (T : M.B)
    (u : ∀ i, A i ≅ M.J.obj (F i)) (t : S ≅ M.J.obj T) :
    Nonempty (FieldForm K w A S) := by
  obtain ⟨e,he⟩ := M.equivariant_baseChange w A S F T u t
  exact ⟨{ V := T ⟶ word F w, ρ := multiplicityAction w K F T, e := e, he := he }⟩

include M in
/-- Any finite palette can be lifted at once along the comparison functor. -/
theorem fieldForm [Finite I] : Nonempty (FieldForm K w A S) := by
  let := M.extension.essSurj
  let := Abelian.hasFiniteBiproducts (C := M.B)
  exact M.realization w A S (M.J.objPreimage ∘ A) (M.J.objPreimage S)
    (fun i => (M.J.objObjPreimageIso (A i)).symm) (M.J.objObjPreimageIso S).symm

end SplitBraidedForm
end CatLib.Frobenius.ColoredBraid
