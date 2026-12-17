/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:41:16 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PivotalParity
public import CatLib.FusionCategory.Symmetric.Positive
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.TensorCategory.Tannaka.SuperTannakian

/-!
# Making a symmetric category positive

Compare the canonical pivot with a positive spherical pivot. Their ratio
is a tensor involution `p` and the symmetry with Koszul sign `(-1)^(ij)`
has positive dimensions. Pulling a symmetric fiber functor back across
this change of symmetry gives a super fiber functor with parity `F(p)`.

See Etingof et al., *Tensor Categories*, Corollary 9.9.14 and Exercise 9.9.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Functor.LaxMonoidal Tannaka
set_option backward.isDefEq.respectTransparency false

namespace Parity
variable {C : Type*} [Category* C] [MonoidalCategory C] (p : Parity C)

/-- The unit is even because its parity is both idempotent and invertible. -/
@[simp] theorem unit : p.app (𝟙_ C) = 𝟙 _ := by
  let a := p.app (𝟙_ C)
  have h := p.natural (λ_ (𝟙_ C)).hom
  rw [p.tensor, tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, p.square, Category.comp_id] at h
  exact (cancel_epi (ρ_ (𝟙_ C)).hom).mp (h.trans (Category.comp_id _).symm)

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Parity on `F` obtained by applying the tensor functor to each component. -/
def map : F ⟶ F where
  app X := F.map (p.app X)
  naturality X Y f := by rw [← F.map_comp, ← F.map_comp, p.natural]

instance map_monoidal : (p.map F).IsMonoidal where
  unit := by change ε F ≫ F.map (p.app (𝟙_ C)) = _; rw [unit, F.map_id, Category.comp_id]
  tensor X Y := by
    change μ F X Y ≫ F.map (p.app (X ⊗ Y)) = (F.map (p.app X) ⊗ₘ F.map (p.app Y)) ≫ _
    rw [p.tensor, μ_natural]

end Parity

section Change
universe w
variable {C : Type*} [Category* C] (k : Type w) [Field k] [NeZero (2 : k)]
  [FusionCategory k C] [SymmetricCategory C] (p : Parity C)

/-- The dimension for the Koszul-modified symmetry is the original trace of parity. -/
theorem Parity.dimension_koszul (X : C) :
    (letI := p.koszul k
     symmetricDimension k X) = ribbonTrace k (symmetricRibbon C) X (p.app X) := by
  have e : η_ X (Xᘁ) ≫ (p.app X ⊗ₘ p.app (Xᘁ : C)) = η_ X (Xᘁ) := by
    rw [← p.tensor, p.natural, p.unit, Category.id_comp]
  have sign := Parity.comp_sign_of_invariant k _ _ (p.square X) (p.square _) _ e
  let r := symmetricRibbon C
  have h' := (letI := p.koszul k; (symmetricRibbon C).pivotalDimension_eq_closure X)
  apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
  apply End.ext
  refine h'.trans ?_
  refine Eq.trans ?_ (r.trace_eq_closure (p.app X)).symm
  let Y := (Xᘁ : C)
  change η_ X Y ≫ (𝟙 X) ▷ Y ≫
    (Parity.sign k (p.app X) (p.app Y) ≫ (β_ X Y).hom) ≫ ε_ X Y =
    η_ X Y ≫ (p.app X ≫ 𝟙 X) ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y
  rw [id_whiskerRight, Category.id_comp, Category.assoc, ← Category.assoc, sign, Category.comp_id,
    Category.assoc]

/-- A symmetric fiber functor for the modified symmetry realizes the
original category in super vector spaces, with parity `F(p_X)`. -/
theorem Parity.exists_superFiberFunctor_of_koszul
    (h : letI := p.koszul k; IsTannakian k C) :
    ∃ (F : C ⥤ ModuleCat.{w} k) (_ : F.Monoidal) (z : TensorAut F),
      IsSuperFiberFunctor F z ∧ ∀ X, F.map (p.app X) = z.asIso.hom.hom.app X := by
  obtain ⟨F,b,hF⟩ := h
  let : F.Monoidal := b.toMonoidal
  have braided (X Y : C) : μ F X Y ≫ F.map (p.cross k X Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
    let := p.koszul k
    exact Functor.LaxBraided.braided (F := F) X Y
  let z := asTensorAut (p.map F)
  have sq (X : C) : F.map (p.app X) ≫ F.map (p.app X) = 𝟙 _ := by
    rw [← F.map_comp, p.square, F.map_id]
  refine ⟨F, inferInstance, z, ⟨hF, ?_, ?_⟩, fun _ => rfl⟩
  · apply Aut.ext
    apply Iso.ext
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext X
    exact sq X
  · let := hF.linear
    let := hF.preservesFiniteLimits
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    intro X Y
    change μ F X Y ≫ F.map (β_ X Y).hom =
      (sign k (F.map (p.app X)) (F.map (p.app Y)) ≫ (β_ (F.obj X) (F.obj Y)).hom) ≫ μ F Y X
    have eq := braided X Y
    rw [cross, F.map_comp, ← Category.assoc, map_sign, Category.assoc] at eq
    rw [Category.assoc, ← eq, ← Category.assoc, sign_square k _ _ (sq X) (sq Y),
      Category.id_comp]

/-- Forgetting the specified lift gives the super-Tannakian property. -/
theorem Parity.isSuperTannakian_of_koszul
    (h : letI := p.koszul k; IsTannakian k C) : IsSuperTannakian k C := by
  obtain ⟨F, m, z, hF, _⟩ := p.exists_superFiberFunctor_of_koszul k h
  exact ⟨F, m, z, hF⟩

end Change

section Positive
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

/-- Every symmetric complex fusion category has a tensor involution which
makes its Koszul modification positive, `dim'(X) = FPdim(X)`. -/
theorem exists_positive_symmetry :
    ∃ p : Parity C, letI := p.koszul ℂ; IsPositiveSymmetric C := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨q, hq, pos⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
      (IsIntegralFusion.isWeaklyIntegral ℂ (integral_of_symmetric (C := C))))
  let r := symmetricRibbon C
  let u := r.toBraidingTwist.toPivotal
  let p := u.parity ℂ q r.isSpherical hq
  refine ⟨p, fun i => (p.dimension_koszul ℂ i.rep).trans ?_⟩
  change quantumDimension ℂ ((u.ratio q).app i.rep ≫ u.iso.hom.app i.rep) = _
  rw [u.ratio_comp ℂ q]
  exact q.dimension_eq_fpDim_of_positive pos i

end Positive
end CatLib
