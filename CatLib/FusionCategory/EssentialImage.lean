/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:00:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Embedding
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Essential images of fully faithful fusion functors

A fully faithful linear tensor functor identifies the source with the
fusion subcategory on its simple images. In particular its image has the
same global Frobenius–Perron dimension as its source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Linear k] (ff : F.FullyFaithful)

include ff in
/-- Full faithfulness identifies endomorphism spaces. Thus a simple `X` has simple image `FX`. -/
theorem simple (X : C) [Simple X] : Simple (F.obj X) := by
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := X)) (ff.map_bijective X X)
  exact (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
    (e.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one k X))

include ff in
/-- Every simple constituent of `FX` is isomorphic to the image of a simple of `C`. -/
theorem constituent {X : C} {T : D} [Simple T] (p : T ⟶ F.obj X) (hp : p ≠ 0) : F.essImage T := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have pos := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨p, hp⟩
  rw [FusionCenter.hom_finrank_image k F] at pos
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left hi)
  let := simple k F ff i.rep
  let := isIso_of_hom_simple hf
  exact ⟨i.rep, ⟨(asIso f).symm⟩⟩

variable [F.Monoidal]

/-- The fusion subcategory on labels `i` for which `i.rep ≅ F(X)` for some `X`. -/
def classes : ClosedSimpleClasses k D := ClosedSimpleClasses.ofTensorClosed k
  (fun i => F.essImage i.rep)
  ⟨𝟙_ C, ⟨(Functor.Monoidal.εIso F).symm ≪≫ (fusionUnitClassRepIso k).symm⟩⟩ (by
    rintro i j l ⟨X,⟨s⟩⟩ ⟨Y,⟨t⟩⟩ nz
    obtain ⟨p,hp⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let e := asIso (s.inv ⊗ₘ t.inv) ≪≫ Functor.Monoidal.μIso F X Y
    apply constituent k F ff (p ≫ e.hom)
    intro z
    exact hp ((cancel_mono e.hom).mp (z.trans zero_comp.symm)))

/-- Objects supported on image labels are precisely the essential image of `F`. -/
theorem property (Z : D) : (classes k F ff).property Z ↔ F.essImage Z := by
  classical
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k Z
    let V (j : Fin n) := (v j).rep
    have hj (j : Fin n) : F.essImage (V j) := by
      apply h (v j)
      refine ⟨biproduct.ι V j ≫ e.inv, fun z => ?_⟩
      have zero : biproduct.ι V j = 0 := (cancel_mono e.inv).mp (z.trans zero_comp.symm)
      exact id_nonzero _ (by simpa [zero] using (biproduct.ι_π_self V j).symm)
    let W (j : Fin n) := (hj j).witness
    refine ⟨⨁ W, ⟨F.mapBiproduct W ≪≫ ?_ ≪≫ e.symm⟩⟩
    exact biproduct.mapIso (fun j => (hj j).getIso)
  · rintro ⟨X,⟨e⟩⟩ i ⟨p,hp⟩
    apply constituent k F ff (p ≫ e.inv)
    intro z
    exact hp ((cancel_mono e.inv).mp (z.trans zero_comp.symm))

/-- `FPdim(im F) = FPdim(C)` for the full fusion image of a linear tensor embedding. -/
theorem fpDim [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] :
    (classes k F ff).fpDim = fusionGlobalFPDim (C := C) k := by
  rw [← ClosedSimpleClasses.fpDim_top]
  apply ClosedSimpleClasses.fpDim_eq_of_embedding _ _ F ff (fun i => simple k F ff i.rep)
  · intro X
    rw [property]
    simp [F.obj_mem_essImage]
  · exact fun Z h => (property k F ff Z).mp h

end CatLib.FusionImage
