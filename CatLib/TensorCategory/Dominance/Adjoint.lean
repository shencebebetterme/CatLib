/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:19:11 +08:00
-/
module

public import CatLib.CategoryTheory.AdditiveAdjunction
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.TensorCategory.Dominance.Projectives
public import CatLib.TensorCategory.ExactSequence.Central.Projection
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Tannaka.Separator

/-! # Projectives in the image of a tensor functor's right adjoint

When only the target is finite, the right adjoint of a dominant tensor
functor supplies the uniform bound needed for projective lifting.
The projection formula realizes the whole tensor orbit of the image
of a projective inside images of projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory TensorFunctor
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C]

include k in
/-- Injective and projective objects coincide even without assuming
finitely many simple objects or enough projectives. -/
theorem MultitensorCategory.projective_of_injective (I : C) [hi : Injective I] :
    Projective I := by
  let e := rightDualIso (RightRigidCategory.rightDual (ᘁI)).exact (HasLeftDual.exact (Y := I))
  have := Injective.of_iso e.symm hi
  have : Projective (ᘁI) := by
    constructor
    intro X Y f p ep
    have ex := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      (inferInstanceAs (Mono (kernel.ι p))) ep
    have : Mono (pᘁ) := (rightDual_shortExact k _ ex).mono_f
    obtain ⟨g, hg⟩ := Injective.factors (fᘁ) (pᘁ)
    obtain ⟨u, hu⟩ := (rightAdjointMateEquiv (ᘁI) X).surjective g
    refine ⟨u, (rightAdjointMateEquiv _ _).injective ?_⟩
    rw [rightAdjointMateEquiv_apply] at hu
    rw [rightAdjointMateEquiv_apply, comp_rightAdjointMate, hu, hg, rightAdjointMateEquiv_apply]
  exact Projective.of_iso e (projective_dual (ᘁI))

section
variable [MultitensorCategory k D] {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

include k a in
/-- A right adjoint to a strong monoidal functor preserves projectives,
by injectivity of projectives and exactness of the left adjoint. -/
theorem TensorFunctor.projective_rightAdjoint (Y : D) [Projective Y] :
    Projective (R.obj Y) := by
  let := a.isLeftAdjoint
  let := preservesMonomorphisms_of_rightExactMonoidal k F
  let := a.map_injective Y (injective_of_projective Y)
  exact MultitensorCategory.projective_of_injective k _

end

section
variable [FiniteMultitensorCategory k D] {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C}
    (a : F ⊣ R)

omit [F.Monoidal] in
include k a in
private theorem summand_retract {Q E : D} [Projective Q] (hs : IsSeparator E)
    (Z : C) (ind : Indecomposable Z) (r : Retract Z (R.obj Q)) :
    Nonempty (Retract Z (R.obj E)) := by
  let := (adjunction_additive a).2
  obtain ⟨n, ⟨s⟩⟩ := projective_retract_of_separator k hs Q
  let t := (s.map R).trans (Retract.ofIso (R.mapBiproduct (fun _ : Fin n => E)))
  have : FiniteDimensional k (End Z) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨j, u⟩ := retract_of_sum k (fun _ : Fin n => R.obj E) ind (r.trans t)
  exact u

include k a in
/-- Dominance and existence of the right adjoint imply that the
composite `R ⋙ F` preserves projectives, with only the target finite. -/
theorem IsDominant.projective_counit_source (dom : IsDominant F)
    (Q : D) [Projective Q] : Projective (F.obj (R.obj Q)) := by
  let := (adjunction_additive a).1
  obtain ⟨E, hp, hs⟩ := FiniteAbelianCategory.exists_projective_separator k (C := D)
  let Y := F.obj (R.obj E)
  have := projective_rightAdjoint k a Q
  obtain ⟨n,V,h,⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := k) (R.obj Q)).exists_indecomposable_decomposition
  have : ∀ j, Projective ((F.obj ∘ V) j) := by
    intro j
    let u := (Retract.mk (biproduct.ι V j) (biproduct.π V j) (by simp)).trans
      (Retract.ofIso e.symm)
    have := u.projective
    obtain ⟨r⟩ := summand_retract k a hs _ (h j) u
    apply ProjectiveLifting.projective_of_bound k F dom (h j) Y (r.map F)
      (ProjectiveLifting.size k Y Y)
    rintro M _ ho ⟨W, ⟨t⟩⟩
    apply ProjectiveLifting.bound_of_summands k F Y M ho
    intro Z ind s
    have := projective_tensor_left (F.obj W) Q
    let v := (((s.trans (Retract.ofIso t)).trans (u.map (tensorLeft W))).trans
      (Retract.ofIso (leftFormula a W Q)))
    obtain ⟨r'⟩ := summand_retract k a hs Z ind v
    exact ⟨r'.map F⟩
  exact Projective.of_iso (F.mapIso e ≪≫ F.mapBiproduct V).symm (projective_biproduct (F.obj ∘ V))

end

end CatLib
