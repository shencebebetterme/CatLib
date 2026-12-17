/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:27 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Caps
public import CatLib.FusionCategory.Dimension.RectangularGram
public import CatLib.NumberTheory.TotalPositivityQuotient
import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Gram matrices of postcomposition

For an arrow `u : A ⟶ I` with simple target, the right dimension of `u* ≫ u`
is an eigenvalue of the Gram matrix of postcomposition by `u`. If nonzero
it is a totally positive algebraic integer. The proof uses neither a tensor
product on objects nor simplicity of `A`.

See Quan Chen, *Pivotal and spherical structures on fusion 2-categories*,
Proposition 4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Matrix

variable {B : Type*} [Bicategory B] {X A I : B}
  (k : Type*) [Field k]

section Linear
variable [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Postcomposing by adjoint arrows gives the linear correspondence
`Hom(v ≫ u, i) ≃ₗ[k] Hom(v, i ≫ w)` when `u ⊣ w`. -/
def postcompHomLinearEquiv [LocallyLinear k B] {u : A ⟶ I} {w : I ⟶ A}
    (a : Bicategory.Adjunction u w) (v : X ⟶ A) (i : X ⟶ I) :
    (v ≫ u ⟶ i) ≃ₗ[k] (v ⟶ i ≫ w) where
  toEquiv := a.homEquiv₂
  map_add' f g := by
    change a.homEquiv₂ (f + g) = a.homEquiv₂ f + a.homEquiv₂ g
    simp only [Bicategory.Adjunction.homEquiv₂_apply, LocallyAdditive.add_whiskerRight,
      Preadditive.comp_add]
  map_smul' r f := by
    change a.homEquiv₂ (r • f) = r • a.homEquiv₂ f
    simp only [Bicategory.Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight,
      Linear.comp_smul]

/-- The `(i,v)` entry counts maps `i ⟶ v ≫ u` between the chosen
representatives of simple classes and their images. -/
def postcompMultiplicity (X : B) (u : A ⟶ I) :
    Matrix (SimpleClass (X ⟶ I)) (SimpleClass (X ⟶ A)) ℤ :=
  fun i v => Module.finrank k (i.rep ⟶ v.rep ≫ u)

end Linear

variable [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

/-- In the loop category of `I`, the multiplicity matrix of the right
adjoint is the transpose of that of the original arrow. -/
theorem postcompMultiplicity_adjoint [HasAdjoints B] {u : A ⟶ I} {w : I ⟶ A}
    (a : Bicategory.Adjunction u w) :
    postcompMultiplicity k I w = (postcompMultiplicity k I u)ᵀ := by
  let := endRigid I
  let := end_isMultifusion k I
  ext v i
  exact congrArg (Nat.cast : ℕ → ℤ)
    (((postcompHomLinearEquiv k a v.rep i.rep).finrank_eq).symm.trans
      (simple_hom_finrank_swap k i.rep (v.rep ≫ u)).symm)

namespace StateSum.Planar

variable (P : Planar B) [SimpleObject I]

/-- The scalar right trace of a strand ending at a simple object `I`. -/
def scalarRightTrace (X I : B) [SimpleObject I] : CyclicTrace k (X ⟶ I) k where
  tr f := (scalar k I).toLinearMap.comp ((P.rightTrace k X I).tr f)
  cyclic u v := congrArg (scalar k I) (P.cyclic_right u v)

/-- The right planar dimension `R(f)` of an arrow ending at a simple object. -/
def rightDim (f : X ⟶ I) : k := scalar k I ((P.dual f).right (𝟙 f))

theorem rightDim_iso {f g : X ⟶ I} (e : f ≅ g) :
    P.rightDim k f = P.rightDim k g := by
  simpa only [rightDim, Iso.hom_inv_id, Iso.inv_hom_id] using
    congrArg (scalar k I) (P.cyclic_right e.hom e.inv)

/-- The dimension of the identity loop at a simple object is one. -/
theorem rightDim_id (c : Compatible P) (I : B) [SimpleObject I] :
    P.rightDim k (𝟙 I) = 1 := by
  rw [rightDim, (c.identity I).right]
  simp [Ambi.right, Ambi.identity, Bicategory.Adjunction.id]

/-- Right dimensions multiply under composition through a simple object. -/
theorem rightDim_comp (c : Compatible P) [SimpleObject A] (f : X ⟶ A) (g : A ⟶ I) :
    P.rightDim k (f ≫ g) = P.rightDim k f * P.rightDim k g := by
  let := LocallyFiniteSemisimple.finite (k := k) A A
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k ((P.dual f).right (𝟙 f))
  unfold rightDim
  rw [(c.comp f g).right, ← id_whiskerRight, Ambi.comp_right, ← hr,
    LocallyLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.inv_hom_id, map_smul, scalar_id, smul_eq_mul, mul_one]
  exact map_smul ((P.scalarRightTrace k A I).tr g) r (𝟙 g)

/-- For the postcomposition matrix `N` of `u`, the vector of simple right
dimensions `d` satisfies `N Nᵀ d = R(u* ≫ u) d`. -/
theorem rightDim_gram_eigenvector (c : Compatible P) (u : A ⟶ I)
    [Fintype (SimpleClass (I ⟶ I))] [Fintype (SimpleClass (I ⟶ A))] :
    let N := (postcompMultiplicity k I u).map (Int.castRingHom k)
    let d := fun i : SimpleClass (I ⟶ I) => P.rightDim k i.rep
    N *ᵥ (Nᵀ *ᵥ d) = P.rightDim k ((P.dual u).star ≫ u) • d := by
  let := LocallyFiniteSemisimple.finite (k := k) I I
  let := LocallyFiniteSemisimple.finite (k := k) I A
  let := P.hasAdjoints
  intro N d
  let b := fun j : SimpleClass (I ⟶ A) => P.rightDim k (j.rep ≫ u)
  have first : Nᵀ *ᵥ d = b := by
    funext j
    change ∑ i : SimpleClass (I ⟶ I),
      ((Module.finrank k (i.rep ⟶ j.rep ≫ u) : ℤ) : k) * d i = b j
    simp only [Int.cast_natCast]
    exact trace_id_simples (P.scalarRightTrace k I I)
      (LocallyFiniteSemisimple.semisimple (k := k) (j.rep ≫ u))
  have trans : N = ((postcompMultiplicity k I (P.dual u).star).map (Int.castRingHom k))ᵀ := by
    rw [postcompMultiplicity_adjoint k (P.dual u).out]
    rfl
  rw [first, trans]
  funext i
  change ∑ j : SimpleClass (I ⟶ A),
      ((Module.finrank k (j.rep ⟶ i.rep ≫ (P.dual u).star) : ℤ) : k) * b j =
    P.rightDim k ((P.dual u).star ≫ u) * P.rightDim k i.rep
  simp only [Int.cast_natCast]
  rw [mul_comm, ← P.rightDim_comp k c,
    ← P.rightDim_iso k (α_ i.rep (P.dual u).star u)]
  have e := trace_id_simples (pullTrace (P.scalarRightTrace k I I) (postcomp I u))
    (LocallyFiniteSemisimple.semisimple (k := k) (i.rep ≫ (P.dual u).star))
  change ∑ j : SimpleClass (I ⟶ A),
    (Module.finrank k (j.rep ⟶ i.rep ≫ (P.dual u).star) : k) *
      (P.scalarRightTrace k I I).tr (j.rep ≫ u) (𝟙 j.rep ▷ u) =
    (P.scalarRightTrace k I I).tr _ (𝟙 (i.rep ≫ (P.dual u).star) ▷ u) at e
  simp only [id_whiskerRight] at e
  exact e

/-- Whenever `R(u* ≫ u)` is nonzero, it is a totally positive algebraic
integer. The target `I` may be any simple object. -/
theorem right_gram_totallyPositive [CharZero k] (c : Compatible P) (u : A ⟶ I)
    (hne : P.rightDim k ((P.dual u).star ≫ u) ≠ 0) :
    IsTotallyPositiveAlgebraic (P.rightDim k ((P.dual u).star ≫ u)) ∧
      IsIntegral ℤ (P.rightDim k ((P.dual u).star ≫ u)) := by
  let := LocallyFiniteSemisimple.finite (k := k) I I
  let := LocallyFiniteSemisimple.finite (k := k) I A
  let := SimpleClass.fintype k (I ⟶ I)
  let := SimpleClass.fintype k (I ⟶ A)
  refine FusionCenter.rectangularGram_totallyPositive k (postcompMultiplicity k I u)
    (fun i => P.rightDim k i.rep) ?_ _ hne (P.rightDim_gram_eigenvector k c u)
  intro h
  have nz := congrFun h (SimpleClass.of (𝟙 I))
  change P.rightDim k (SimpleClass.of (𝟙 I)).rep = 0 at nz
  rw [P.rightDim_iso k (SimpleClass.repOfIso (𝟙 I)), P.rightDim_id k c] at nz
  exact one_ne_zero nz

end StateSum.Planar
end CatLib.TwoCategory
