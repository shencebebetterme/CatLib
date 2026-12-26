/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:26:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Squared norms from pairs of duality structures

Given exact pairings `X ⊣ Y` and `Y ⊣ X`, one can close the cup of either
pairing with the cap of the other. Their two scalars multiply to the squared
norm of `X` when `X` is simple. The two closures are functorial for linear
strong monoidal functors and multiplicative for tensor products of pairings.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, Section 7.21.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] {X Y A B : C}

/-- Close the cup of `a` with the cap of `b`, reading the scalar on `𝟙_ C`. -/
def pairingTrace (a : ExactPairing X Y) (b : ExactPairing Y X) : k :=
  (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (End.of (a.coevaluation' ≫ b.evaluation'))

/-- With the two opposite pairings, multiply the scalars of both closures. -/
def pairingNorm (a : ExactPairing X Y) (b : ExactPairing Y X) : k :=
  pairingTrace k a b * pairingTrace k b a

/-- The closure has value `z` iff its two maps compose to `z • 𝟙 _`. -/
theorem pairingTrace_eq_iff (a : ExactPairing X Y) (b : ExactPairing Y X) (z : k) :
    pairingTrace k a b = z ↔ a.coevaluation' ≫ b.evaluation' = z • 𝟙 _ := by
  rw [pairingTrace, AlgEquiv.symm_apply_eq]
  change End.of _ = algebraMap k (End (𝟙_ C)) z ↔ _
  rw [Algebra.algebraMap_eq_smul_one]
  exact ⟨fun h => congrArg End.asHom h, End.ext⟩

/-- The actual cup–cap composite as a scalar on the tensor unit. -/
theorem pairingTrace_asHom (a : ExactPairing X Y) (b : ExactPairing Y X) :
    a.coevaluation' ≫ b.evaluation' = pairingTrace k a b • 𝟙 _ := by
  exact (pairingTrace_eq_iff k a b _).mp rfl

/-- A comparison `s : X ≅ Xᘁᘁ` gives the opposite pairing `Xᘁ ⊣ X`. -/
abbrev reversePairing {E : Type*} [Category* E] [MonoidalCategory E] [RightRigidCategory E]
    {U : E} (s : U ≅ (doubleDual E).obj U) : ExactPairing (Uᘁ : E) U :=
  @exactPairingCongrRight E _ _ _ _ _ (HasRightDual.exact (X := (Uᘁ : E))) s

/-- The two closures recover the two quantum traces appearing in `|X|²`. -/
theorem pairingNorm_reverse (s : X ≅ (doubleDual C).obj X) :
    pairingNorm k (HasRightDual.exact (X := X)) (reversePairing s) = squaredNormOfIso k s := by
  rw [squaredNormOfIso_eq]
  unfold pairingNorm pairingTrace
  congr 2
  apply End.ext
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (Xᘁ : C) ◁ s.inv) ≫ ε_ X (Xᘁ) =
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (rightAdjointMate s.inv) ▷ _ ≫ ε_ ((doubleDual C).obj X) (((doubleDual C).obj X)ᘁ)
  rw [Category.assoc]
  exact congrArg (fun f => η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ f)
    (rightAdjointMate_comp_evaluation s.inv).symm

/-- Changing the dual from `Y` to an isomorphic object `B` leaves both closures unchanged. -/
theorem pairingNorm_congr [a : ExactPairing X Y] [b : ExactPairing Y X] (e : B ≅ Y) :
    pairingNorm k (exactPairingCongrRight e : ExactPairing X B)
      (exactPairingCongrLeft e : ExactPairing B X) = pairingNorm k a b := by
  unfold pairingNorm pairingTrace
  have h₁ : (a.coevaluation' ≫ X ◁ e.inv) ≫ X ◁ e.hom ≫ b.evaluation' =
      a.coevaluation' ≫ b.evaluation' := by
    rw [Category.assoc, ← Category.assoc (X ◁ e.inv), ← whiskerLeft_comp, Iso.inv_hom_id]
    simp
  have h₂ : (b.coevaluation' ≫ e.inv ▷ X) ≫ e.hom ▷ X ≫ a.evaluation' =
      b.coevaluation' ≫ a.evaluation' := by
    rw [Category.assoc, ← Category.assoc (e.inv ▷ X), ← comp_whiskerRight, Iso.inv_hom_id]
    simp
  exact congrArg₂ (· * ·) (congrArg (fun f =>
    (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (End.of f)) h₁)
    (congrArg (fun f => (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (End.of f)) h₂)

/-- Comparing two exact pairings and transporting back recovers the original
cup and cap. -/
theorem exactPairingCongrRight_rightDualIso {E : Type*} [Category* E] [MonoidalCategory E]
    {U V W : E} (p : ExactPairing U V) (q : ExactPairing U W) :
    @exactPairingCongrRight E _ _ _ _ _ q (rightDualIso p q) = p := by
  have ext (r s : ExactPairing U V) (cu : r.coevaluation' = s.coevaluation')
      (ca : r.evaluation' = s.evaluation') : r = s := by
    cases r
    cases s
    simp_all
  apply ext
  · exact rightDualIso_coevaluation q p
  · exact rightDualIso_evaluation p q

/-- On a simple object the norm does not depend on either choice of duality pairing. -/
theorem pairingNorm_eq [IsAlgClosed k] [Simple X] (a : ExactPairing X Y) (b : ExactPairing Y X)
    (s : X ≅ (doubleDual C).obj X) : pairingNorm k a b = squaredNormOfIso k s := by
  let c := HasRightDual.exact (X := X)
  let e := rightDualIso c a
  let d := @exactPairingCongrLeft C _ _ _ _ _ b e
  let z := HasRightDual.exact (X := (Xᘁ : C))
  have h : pairingNorm k c d = pairingNorm k a b := by
    have h' := pairingNorm_congr k (a := a) (b := b) e
    rw [show @exactPairingCongrRight C _ _ _ _ _ a e = c from
      exactPairingCongrRight_rightDualIso c a] at h'
    exact h'
  rw [← h,squaredNormOfIso_independent k s (rightDualIso d z), ← pairingNorm_reverse]
  exact congrArg (pairingNorm k c) (exactPairingCongrRight_rightDualIso d z).symm

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Strong linear tensor functors preserve the scalar of a closure. -/
theorem pairingTrace_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [a : ExactPairing X Y] [b : ExactPairing Y X] :
    pairingTrace k (mapExactPairing F X Y) (mapExactPairing F Y X) = pairingTrace k a b := by
  rw [pairingTrace_eq_iff]
  change (ε F ≫ F.map a.coevaluation' ≫ δ F X Y) ≫
    μ F X Y ≫ F.map b.evaluation' ≫ η F = _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Category.assoc (F.map _),
    ← F.map_comp, pairingTrace_asHom, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η]

/-- Both closures, hence their product, are preserved by any linear strong tensor functor. -/
theorem pairingNorm_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [a : ExactPairing X Y] [b : ExactPairing Y X] :
    pairingNorm k (mapExactPairing F X Y) (mapExactPairing F Y X) = pairingNorm k a b := by
  unfold pairingNorm
  rw [pairingTrace_map, pairingTrace_map]

/-- Nesting the two cups in the pairing for `X ⊗ A` gives a product of scalars. -/
theorem pairingTrace_tensor [a : ExactPairing X Y] [b : ExactPairing Y X]
    [c : ExactPairing A B] [d : ExactPairing B A] :
    pairingTrace k (ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := A) (Y₂ := B))
      (ExactPairing.tensor (X₁ := B) (Y₁ := A) (X₂ := Y) (Y₂ := X)) =
        pairingTrace k a b * pairingTrace k c d := by
  rw [pairingTrace_eq_iff]
  change (a.coevaluation' ⊗≫ (X ◁ c.coevaluation') ▷ Y ⊗≫ 𝟙 ((X ⊗ A) ⊗ (B ⊗ Y))) ≫
    (𝟙 ((X ⊗ A) ⊗ (B ⊗ Y)) ⊗≫ X ◁ (d.evaluation' ▷ Y) ⊗≫ b.evaluation') = _
  calc
    _ = a.coevaluation' ≫ ((ρ_ X).inv ≫ X ◁ (c.coevaluation' ≫ d.evaluation') ≫
        (ρ_ X).hom) ▷ Y ≫ b.evaluation' := by monoidal
    _ = _ := by
      rw [pairingTrace_asHom]
      simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, MonoidalLinear.smul_whiskerRight,
        id_whiskerRight, pairingTrace_asHom, smul_smul]
      rw [mul_comm]

/-- The norm of `X ⊗ A` with the induced pairings is the product of the two norms. -/
theorem pairingNorm_tensor [a : ExactPairing X Y] [b : ExactPairing Y X]
    [c : ExactPairing A B] [d : ExactPairing B A] :
    pairingNorm k (ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := A) (Y₂ := B))
      (ExactPairing.tensor (X₁ := B) (Y₁ := A) (X₂ := Y) (Y₂ := X)) =
        pairingNorm k a b * pairingNorm k c d := by
  unfold pairingNorm
  rw [pairingTrace_tensor, pairingTrace_tensor]
  ac_rfl

theorem pairingNorm_swap (a : ExactPairing X Y) (b : ExactPairing Y X) :
    pairingNorm k a b = pairingNorm k b a := mul_comm _ _

variable [IsAlgClosed k]

/-- Compute the norm using opposite pairings on any isomorphic object. -/
theorem pairingNorm_eq_of_iso [Simple A] (a : ExactPairing X Y) (b : ExactPairing Y X)
    (e : A ≅ X) (s : A ≅ (doubleDual C).obj A) : pairingNorm k a b = squaredNormOfIso k s := by
  have h := pairingNorm_congr k (a := b) (b := a) e
  rw [pairingNorm_swap, pairingNorm_swap k b a] at h
  rw [← h]
  exact pairingNorm_eq k _ _ s

/-- Squared norms of simples are invariant under isomorphism. -/
theorem squaredNormOfIso_congr [Simple A] (e : A ≅ X)
    (s : A ≅ (doubleDual C).obj A) (t : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso k s = squaredNormOfIso k t := by
  rw [← pairingNorm_reverse k t]
  exact (pairingNorm_eq_of_iso k _ _ e s).symm

/-- A linear tensor functor preserves squared norms whenever the image is simple. -/
theorem squaredNormOfIso_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [Simple (F.obj X)]
    (s : X ≅ (doubleDual C).obj X) (t : F.obj X ≅ (doubleDual D).obj (F.obj X)) :
    squaredNormOfIso k t = squaredNormOfIso k s := by
  rw [← pairingNorm_reverse k s, ← pairingNorm_map k F (b := reversePairing s)]
  exact (pairingNorm_eq k _ _ t).symm

/-- If `A ≅ X ⊗ Y` is simple, its squared norm is `|X|² * |Y|²`. -/
theorem squaredNormOfIso_tensor [Simple A] (e : A ≅ X ⊗ Y)
    (s : X ≅ (doubleDual C).obj X) (t : Y ≅ (doubleDual C).obj Y)
    (u : A ≅ (doubleDual C).obj A) :
    squaredNormOfIso k u = squaredNormOfIso k s * squaredNormOfIso k t := by
  rw [← pairingNorm_reverse k s, ← pairingNorm_reverse k t, ← pairingNorm_tensor]
  exact (pairingNorm_eq_of_iso k _ _ e u).symm

end CatLib.FusionCenter
