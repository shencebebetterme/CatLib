/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:14:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-! # Testing exactness on simple quotients

For a right exact functor between abelian categories, it suffices to check
injectivity at the left of short exact sequences ending in simple objects
if the source is a length category. The property descends from a finer
epimorphism, by a pullback argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.ExactOnSimpleQuotients
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    (H : C ⥤ A) [H.Additive] [PreservesFiniteColimits H]
    {X Y Z : C}

/-- The first three objects of the kernel-cokernel sequence. -/
private abbrev kernels (p : X ⟶ Y) (q : Y ⟶ Z) : ShortComplex C :=
  .mk (kernel.map p (p ≫ q) (𝟙 _) q (by simp))
    (kernel.map (p ≫ q) q p (𝟙 _) (by simp))
    (by simp [← cancel_mono (kernel.ι q)])

private theorem shortExact_kernels (p : X ⟶ Y) (q : Y ⟶ Z) [Epi p] :
    (kernels p q).ShortExact := by
  have h := kernelCokernelCompSequence_exact p q
  exact .mk' (h.exact 0) (by dsimp [kernels]; infer_instance)
    ((h.exact 1).epi_f ((isZero_cokernel_of_epi p).eq_zero_of_tgt _))

private abbrev presentation (p : X ⟶ Y) : ShortComplex C :=
  .mk (kernel.ι p) p (kernel.condition p)

private theorem shortExact_presentation (p : X ⟶ Y) [Epi p] :
    (presentation p).ShortExact :=
  .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)) (by dsimp [presentation]; infer_instance)
    (by dsimp [presentation]; infer_instance)

private theorem exact_map (S : ShortComplex C) (hS : S.ShortExact) : (S.map H).Exact :=
  ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi H).mp inferInstance S hS).1

/-- If `H` preserves the kernels of two epimorphisms, it preserves the
kernel of their composite, by the four lemma. -/
theorem mono_map_kernel_comp (p : X ⟶ Y) (q : Y ⟶ Z) [Epi p] [Epi q]
    (hp : Mono (H.map (kernel.ι p))) (hq : Mono (H.map (kernel.ι q))) :
    Mono (H.map (kernel.ι (p ≫ q))) := by
  let φ : (kernels p q).map H ⟶ (presentation p).map H :=
    ShortComplex.homMk (𝟙 _) (H.map (kernel.ι (p ≫ q))) (H.map (kernel.ι q))
      (by simp [kernels, presentation, ← Functor.map_comp])
      (by simp [kernels, presentation, ← Functor.map_comp])
  exact ShortComplex.mono_of_mono_of_mono_of_mono φ
    (exact_map H _ (shortExact_kernels p q)) hp (show Mono (𝟙 (H.obj (kernel p))) from inferInstance) hq

omit [PreservesFiniteColimits H] [H.Additive] [Abelian A] in
/-- Postcomposing by a monomorphism does not change the kernel. -/
theorem mono_map_kernel_postcomp (p : X ⟶ Y) (q : Y ⟶ Z) [Mono q]
    (hp : Mono (H.map (kernel.ι p))) : Mono (H.map (kernel.ι (p ≫ q))) := by
  have eq : (kernelCompMono p q).hom ≫ kernel.ι p = kernel.ι (p ≫ q) := by simp
  rw [← eq, Functor.map_comp]
  infer_instance

/-- If an epimorphism `e` factors through `p`, the projection of their pullback
to the domain of `e` splits. The other projection has the same kernel as `e`,
whose inclusion stays monic by hypothesis. -/
theorem mono_map_kernel_of_factorization {P : C} (e : P ⟶ Z) [Epi e]
    (he : Mono (H.map (kernel.ι e))) (p : Y ⟶ Z) [Epi p] (a : P ⟶ Y) (ha : a ≫ p = e) :
    Mono (H.map (kernel.ι p)) := by
  let r := pullback.fst p e
  let s := pullback.snd p e
  have sq : IsPullback r s p e := IsPullback.of_hasPullback p e
  have hr : Mono (H.map (kernel.ι r) ≫ H.map s) := by
    have iso := isIso_kernel_map_of_isPullback sq
    rw [← Functor.map_comp, ← kernel.lift_ι e (kernel.ι r ≫ s)
      (by rw [Category.assoc, ← sq.w, kernel.condition_assoc, zero_comp]), Functor.map_comp]
    exact mono_comp (H.map (kernel.map r e s p sq.w)) _
  let i : P ⟶ pullback p e := pullback.lift a (𝟙 P) (by simp [ha])
  have hi : i ≫ s = 𝟙 P := by simp [i,s]
  let split := ShortComplex.Splitting.ofExactOfSection (presentation s)
    (shortExact_presentation s).exact i hi (shortExact_presentation s).mono_f
  have hs : Mono (H.map (kernel.ι s)) := (split.map H).mono_f
  have inj : Mono (H.map (kernel.ι s) ≫ H.map r) := by
    apply Preadditive.mono_of_cancel_zero
    intro V z hz
    obtain ⟨W, π, hπ, a, ha⟩ := (exact_map H _ (shortExact_presentation r)).exact_up_to_refinements
      (z ≫ H.map (kernel.ι s)) (by rwa [Category.assoc])
    change π ≫ z ≫ H.map (kernel.ι s) = a ≫ H.map (kernel.ι r) at ha
    have az : a = 0 := by
      apply (cancel_mono (H.map (kernel.ι r) ≫ H.map s)).mp
      rw [← Category.assoc, ← ha, Category.assoc, Category.assoc, ← Functor.map_comp,
        kernel.condition, H.map_zero, comp_zero, comp_zero, zero_comp]
    apply (cancel_epi π).mp
    apply (cancel_mono (H.map (kernel.ι s))).mp
    rw [Category.assoc, ha, az, zero_comp, comp_zero, zero_comp]
  have iso := isIso_kernel_map_of_isPullback sq.flip
  have eq : kernel.map s p r e sq.flip.w ≫ kernel.ι p = kernel.ι s ≫ r := by simp
  have : Mono (H.map (kernel.map s p r e sq.flip.w) ≫ H.map (kernel.ι p)) := by
    rw [← Functor.map_comp, eq, Functor.map_comp]
    exact inj
  have h := mono_comp (inv (H.map (kernel.map s p r e sq.flip.w)))
    (H.map (kernel.map s p r e sq.flip.w) ≫ H.map (kernel.ι p))
  rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h
  exact h

omit [PreservesFiniteColimits H] [H.Additive] [Abelian A] in
private theorem mono_map_f (S : ShortComplex C) (hs : S.ShortExact)
    (h : Mono (H.map (kernel.ι S.g))) : Mono (H.map S.f) := by
  let i : S.X₁ ≅ kernel S.g :=
    hs.fIsKernel.conePointUniqueUpToIso (limit.isLimit (parallelPair S.g 0))
  have eq : i.hom ≫ kernel.ι S.g = S.f :=
    IsLimit.conePointUniqueUpToIso_hom_comp hs.fIsKernel (limit.isLimit (parallelPair S.g 0)) .zero
  rw [← eq, Functor.map_comp]
  infer_instance

omit [Abelian A] [H.Additive] [PreservesFiniteColimits H] in
/-- Induction on the quotient reduces left exactness to simple quotients. -/
theorem mono_map_kernel_of_simple
    (test : ∀ (S : C) [Simple S] (W : C) (e : W ⟶ S) [Epi e], Mono (H.map (kernel.ι e)))
    (finite : HasFiniteLength Z) (p : Y ⟶ Z) [Epi p] : Mono (H.map (kernel.ι p)) := by
  obtain ⟨s⟩ := finite
  induction s generalizing Y with
  | zero hz =>
    have := kernel.ι_of_zero (hz.eq_zero_of_tgt p)
    infer_instance
  | snoc S hs simple prev ih =>
    have := hs.epi_g
    let i : S.X₁ ≅ kernel S.g :=
      hs.fIsKernel.conePointUniqueUpToIso (limit.isLimit (parallelPair S.g 0))
    let K := kernels p S.g
    have hk : K.ShortExact := shortExact_kernels p S.g
    have := hk.epi_g
    have hm : Mono (H.map (kernel.ι K.g)) := by
      have h := ih (K.g ≫ i.inv)
      have eq : (kernelCompMono K.g i.inv).inv ≫ kernel.ι (K.g ≫ i.inv) = kernel.ι K.g := by simp
      rw [← eq, Functor.map_comp]
      infer_instance
    have := mono_map_f H K hk hm
    have := test S.X₃ Y (p ≫ S.g)
    have eq : K.f ≫ kernel.ι (p ≫ S.g) = kernel.ι p := by simp [K,kernels]
    rw [← eq, Functor.map_comp]
    infer_instance

/-- For a right exact functor on a length category, it suffices to test the
kernel of each epimorphism onto a simple. Each such epimorphism can first
be refined using `mono_map_kernel_of_factorization`. -/
theorem preservesFiniteLimits (length : ∀ X : C, HasFiniteLength X)
    (test : ∀ (S : C) [Simple S] (W : C) (e : W ⟶ S) [Epi e], Mono (H.map (kernel.ι e))) :
    PreservesFiniteLimits H := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono H).mpr
  intro S hs
  have := hs.epi_g
  exact ⟨exact_map H S hs, mono_map_f H S hs (mono_map_kernel_of_simple H test (length _) S.g)⟩

end CatLib.ExactOnSimpleQuotients
