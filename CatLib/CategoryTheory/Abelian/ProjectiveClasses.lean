/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:52:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.CategoryTheory.Abelian.Filtrations

/-! # Classes of actual projectives in the projective Grothendieck group

The projective covers of simple representatives supply the basis indexed by
indecomposable projectives. This gives a class for every projective object and
an endomorphism of the group for each additive functor preserving projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

/-- Choose an indecomposable projective representing the given class. -/
def IndecomposableProjectiveClass.rep (i : IndecomposableProjectiveClass C) : C :=
  ((fromSkeleton _).obj i).obj

instance (i : IndecomposableProjectiveClass C) : Projective i.rep :=
  ((fromSkeleton _).obj i).property.1

theorem IndecomposableProjectiveClass.indecomposable (i : IndecomposableProjectiveClass C) :
    Indecomposable i.rep := ((fromSkeleton _).obj i).property.2

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
namespace SimpleProjectiveCovers
variable (P : SimpleProjectiveCovers C)

/-- The indecomposable projective class with simple top `i`. -/
def coverClass (i : SimpleClass C) : IndecomposableProjectiveClass C :=
  toSkeleton (⟨P.obj i, P.projective i, (P.isCover i).indecomposable k⟩ :
    ObjectProperty.FullSubcategory (fun X : C => Projective X ∧ Indecomposable X))

/-- The chosen representative of the class of a cover is isomorphic to that cover. -/
def coverClassRepIso (i : SimpleClass C) : (P.coverClass k i).rep ≅ P.obj i :=
  (ObjectProperty.ι (fun X : C => Projective X ∧ Indecomposable X)).mapIso
    (fromSkeletonToSkeletonIso (⟨P.obj i, P.projective i, (P.isCover i).indecomposable k⟩ :
      ObjectProperty.FullSubcategory (fun X : C => Projective X ∧ Indecomposable X)))

include k in
/-- Every indecomposable projective covers a simple. Indeed, a simple quotient
induces a split epimorphism onto the corresponding cover, and the kernel vanishes
by indecomposability. -/
theorem exists_iso_cover (X : C) [Projective X] (h : Indecomposable X) :
    ∃ i, Nonempty (X ≅ P.obj i) := by
  obtain ⟨i, q, hq⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple h.1
  have := (P.isCover i).epi
  let f := Projective.factorThru q (P.π i)
  have : Epi (f ≫ P.π i) := by rw [show f ≫ P.π i = q from Projective.factorThru_comp ..]; exact hq
  have ep := (P.isCover i).epi_of_comp k f
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) ep
  have : Projective (ShortComplex.kernelSequence f).X₃ := P.projective i
  have hzero : IsZero (kernel f) :=
    (h.2 _ _ hs.splittingOfProjective.isoBinaryBiproduct).resolve_right
      ((P.isCover i).indecomposable k).1
  have := Abelian.mono_of_kernel_ι_eq_zero f (hzero.eq_zero_of_src _)
  have := isIso_of_mono_of_epi f
  exact ⟨i, ⟨asIso f⟩⟩

theorem coverClass_surjective : Function.Surjective (P.coverClass k) := by
  intro j
  obtain ⟨i, ⟨e⟩⟩ := P.exists_iso_cover k j.rep j.indecomposable
  refine ⟨i, ?_⟩
  apply Eq.trans _ (toSkeleton_fromSkeleton_obj j)
  exact toSkeleton_eq_toSkeleton_iff.mpr
    ⟨ObjectProperty.isoMk _ (X := ⟨P.obj i, P.projective i, (P.isCover i).indecomposable k⟩)
      (Y := (fromSkeleton _).obj j) e.symm⟩

variable [Fintype (SimpleClass C)]
local notation "K" => ProjectiveGrothendieckGroup C

/-- For a projective `Q`, its class in `K₀` is the sum of the classes of its
indecomposable summands. The coefficients are the dimensions of `Hom(Q, Xᵢ)`
when the simples are split. -/
def projectiveClass (Q : C) [Projective Q] : K :=
  ∑ i : SimpleClass C, Module.finrank k (Q ⟶ i.rep) • Finsupp.single (P.coverClass k i) (1 : ℤ)

/-- Isomorphic projective objects have the same class. -/
theorem projectiveClass_iso {Q R : C} [Projective Q] [Projective R] (e : Q ≅ R) :
    P.projectiveClass k Q = P.projectiveClass k R := by
  simp only [projectiveClass, (Linear.homCongr k e (Iso.refl _)).finrank_eq]

variable (hs : IsSplit k C)
include hs in
/-- Each projective cover contributes its own basis vector. -/
theorem projectiveClass_cover (i : SimpleClass C) :
    P.projectiveClass k (P.obj i) = Finsupp.single (P.coverClass k i) 1 := by
  simp [projectiveClass, P.finrank_hom_rep k hs]

include hs in
/-- It suffices to compare endomorphisms on the classes of the simple covers. -/
theorem projectiveClass_ext {f g : Module.End ℤ K}
    (h : ∀ i, f (P.projectiveClass k (P.obj i)) = g (P.projectiveClass k (P.obj i))) :
    f = g := by
  apply Finsupp.lhom_ext
  intro j n
  obtain ⟨i, rfl⟩ := P.coverClass_surjective k j
  have e := h i
  rw [P.projectiveClass_cover k hs] at e
  rw [← Finsupp.smul_single_one, map_smul, map_smul, e]

/-- A short exact sequence of projectives splits. Thus its middle class
is the sum of its outer classes. -/
theorem projectiveClass_shortExact (S : ShortComplex C) (h : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] [Projective S.X₃] :
    P.projectiveClass k S.X₂ = P.projectiveClass k S.X₁ + P.projectiveClass k S.X₃ := by
  have dim (i : SimpleClass C) : Module.finrank k (S.X₂ ⟶ i.rep) =
      Module.finrank k (S.X₁ ⟶ i.rep) + Module.finrank k (S.X₃ ⟶ i.rep) := by
    let b : (S.X₁ ⊞ S.X₃ ⟶ i.rep) ≃ₗ[k] (S.X₁ ⟶ i.rep) × (S.X₃ ⟶ i.rep) :=
      { toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
        invFun x := biprod.desc x.1 x.2
        left_inv f := by apply biprod.hom_ext' <;> simp
        right_inv x := by simp
        map_add' f g := by simp
        map_smul' r f := by simp }
    exact ((Linear.homCongr k h.splittingOfProjective.isoBinaryBiproduct
      (Iso.refl i.rep)).trans b).finrank_eq.trans (Module.finrank_prod ..)
  simp only [projectiveClass, dim, add_smul, Finset.sum_add_distrib]

variable (F : C ⥤ C) [F.Additive] (hp : ∀ Q : C, Projective Q → Projective (F.obj Q))

/-- The endomorphism sending every basis vector `[Q]` to `[F(Q)]`. -/
def mapProjectives (hp : ∀ Q : C, Projective Q → Projective (F.obj Q)) : Module.End ℤ K :=
  Finsupp.linearCombination ℤ fun j : IndecomposableProjectiveClass C =>
    letI := hp j.rep inferInstance
    P.projectiveClass k (F.obj j.rep)

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- The endomorphism on basis vectors computes the actual class of the image
of any projective, since the functor preserves finite biproducts. -/
theorem mapProjectives_apply (Q : C) [Projective Q] :
    letI := hp Q inferInstance
    P.mapProjectives k F hp (P.projectiveClass k Q) = P.projectiveClass k (F.obj Q) := by
  let := hp Q inferInstance
  let (i : SimpleClass C) := hp (P.obj i) inferInstance
  have basis (i : SimpleClass C) :
      P.mapProjectives k F hp (Finsupp.single (P.coverClass k i) 1) =
        P.projectiveClass k (F.obj (P.obj i)) := by
    let := hp (P.coverClass k i).rep inferInstance
    simpa [mapProjectives] using P.projectiveClass_iso k (F.mapIso (P.coverClassRepIso k i))
  let μ (i : SimpleClass C) := Module.finrank k (Q ⟶ i.rep)
  let V := fun a : (i : SimpleClass C) × Fin (μ i) => P.obj a.1
  have dim (j : SimpleClass C) : Module.finrank k (F.obj Q ⟶ j.rep) =
      ∑ i, μ i * Module.finrank k (F.obj (P.obj i) ⟶ j.rep) := by
    have : PreservesBiproduct V F := by
      -- The finite indexing type can live above the universe of `Type 0`.
      refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
      simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
      erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]
    let e := F.mapIso (P.decomposition k hs Q) ≪≫ F.mapBiproduct V
    rw [((Linear.homCongr k e (Iso.refl j.rep)).trans
      (biproductHomLinearEquiv k (F.obj ∘ V) j.rep)).finrank_eq,
      Module.finrank_pi_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ _ : Fin (μ i), Module.finrank k (F.obj (P.obj i) ⟶ j.rep)) = _
    simp
  rw [projectiveClass, map_sum]
  simp only [map_nsmul, basis, projectiveClass, dim, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

end SimpleProjectiveCovers
end CatLib
