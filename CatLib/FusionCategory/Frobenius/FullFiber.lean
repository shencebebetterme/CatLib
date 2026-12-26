/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:42:07 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.Deligne
public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.LagrangianModules

/-! # The Lagrangian step in a fiber with all colors present

For Lemma 2.4 of Hexagon 2612.01644v2, a connected étale quotient
containing the full collection of generators must be Lagrangian.
Every nonzero local module then has a nonzero ambient invariant.
For a connected fiber with trivial twist this forces the first
conormal quotient to vanish once given its module structure.
-/

@[expose] public section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section General

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (E : C) [MonObj E] (he : IsConnectedEtaleAlgebraObject k E)
    (nd : IsMugerNondegenerate C)

include nd

include he in
/-- A connected étale algebra has squared dimension at most the ambient
global dimension, because its category of local modules has dimension
at least one. -/
theorem dimension_bound :
    fusionFPDim k E ^ 2 ≤ fusionGlobalFPDim (C := C) k := by
  let := LocalModules.braidedFusion k E he
  let := (LocalModules.braidedFusion k E he).rigid
  have h := one_le_fusionGlobalFPDim k (LocalModules E)
  rw [LocalModules.globalFPDim k E he nd] at h
  have hp := fusionFPDim_pos_of_nonzero k E he.not_isZero
  exact (one_le_div (pow_pos hp 2)).mp h

include he in
/-- The inclusion need only be monic on the underlying objects.
No algebra structure on the proposed generator object is assumed. -/
theorem isIso_and_lagrangian {Q : C} (f : Q ⟶ E) [Mono f]
    (hQ : fusionFPDim k Q ^ 2 = fusionGlobalFPDim (C := C) k) :
    IsIso f ∧ IsLagrangianAlgebra k E := by
  have iso : IsIso f := by
    by_contra hf
    have gap := fusionFPDim_gap_of_mono k f hf
    have pos : 0 ≤ fusionFPDim k Q := (TensorCategory.FrobeniusPerron.FPdim_nonneg _)
    have lt : fusionFPDim k Q ^ 2 < fusionFPDim k E ^ 2 :=
      pow_lt_pow_left₀ (by linarith) pos (by decide)
    rw [hQ] at lt
    exact lt.not_ge (dimension_bound k E he nd)
  exact ⟨iso, he, by rw [← fusionFPDim_iso k (asIso f), hQ]⟩

variable (lag : IsLagrangianAlgebra k E)
include lag

/-- A local right module over a Lagrangian algebra is detected by ambient
invariants. The tensor unit of the local module category is the regular
module, whose Hom spaces are identified with those invariants. -/
theorem exists_invariant (M : RightModules E) (loc : IsLocalModule E M)
    (nz : ¬ IsZero M.A) : ∃ x : 𝟙_ C ⟶ M.A, x ≠ 0 := by
  let := lag.1.1.1
  let := LocalModules.braidedFusion k E lag.1
  let X : LocalModules E := ⟨M, loc⟩
  let α := LocalModules.unitHomLinearEquiv k E X
  obtain ⟨n, ⟨e⟩⟩ := (isLagrangianAlgebra_iff_local_units k E lag.1 nd).mp lag X
  by_contra! h
  have vanish (f : 𝟙_ (LocalModules E) ⟶ X) : f = 0 := by
    apply α.injective
    rw [map_zero]
    exact h _
  have z : e.inv = 0 := by
    apply biproduct.hom_ext'
    intro j
    rw [comp_zero]
    exact vanish _
  have hx : 𝟙 X = 0 := by rw [← e.hom_inv_id, z, comp_zero]
  apply nz
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun f : X ⟶ X => f.hom.f) hx

/-- Balancing gives the local-module hypothesis in the application to
the first conormal quotient when both twists are trivial. -/
theorem exists_invariant_of_twist (t : BraidingTwist C) (hE : t.θ.hom.app E = 𝟙 E)
    (M : RightModules E) (hM : t.θ.hom.app M.A = 𝟙 M.A)
    (nz : ¬ IsZero M.A) : ∃ x : 𝟙_ C ⟶ M.A, x ≠ 0 := by
  apply exists_invariant k E nd lag M _ nz
  rw [isLocalModule_iff_twist_linear t hE M, hM]
  simp

/-- If `J ↪ A ↠ E` and `J ↠ M`, trivial twist on `A` forces locality
of `M`. Thus the absence of invariants on `J` gives the vanishing of
`M`, with `M = J/J²` the intended application. -/
theorem isZero_of_quotient (t : BraidingTwist C) {A J : C}
    (hA : t.θ.hom.app A = 𝟙 A) (a : A ⟶ E) [Epi a] (j : J ⟶ A) [Mono j]
    (vanish : ∀ g : 𝟙_ C ⟶ J, g = 0)
    (M : RightModules E) (p : J ⟶ M.A) [Epi p] : IsZero M.A := by
  have hE : t.θ.hom.app E = 𝟙 E := by
    apply (cancel_epi a).mp
    simpa [hA] using t.θ.hom.naturality a
  have hJ : t.θ.hom.app J = 𝟙 J := by
    apply (cancel_mono j).mp
    simpa [hA] using (t.θ.hom.naturality j).symm
  have hM : t.θ.hom.app M.A = 𝟙 M.A := by
    apply (cancel_epi p).mp
    simpa [hJ] using t.θ.hom.naturality p
  by_contra nz
  obtain ⟨x,nx⟩ := exists_invariant_of_twist k E nd lag t hE M hM nz
  let := FusionCategory.projective k (𝟙_ C)
  exact nx (by rw [← Projective.factorThru_comp x p, vanish (Projective.factorThru x p),
    zero_comp])

omit nd lag [IsAlgClosed k] [CharZero k] [BraidedCategory C] [MonObj E] in
/-- A quotient between connected objects is injective on invariants. -/
theorem injective_invariants {A : C}
    (hc : Module.finrank k (𝟙_ C ⟶ A) = 1) (he : Module.finrank k (𝟙_ C ⟶ E) = 1)
    (a : A ⟶ E) [Epi a] : Function.Injective (Linear.rightComp k (𝟙_ C) a) := by
  let := FusionCategory.projective k (𝟙_ C)
  have sur : Function.Surjective (Linear.rightComp k (𝟙_ C) a) :=
    fun x => ⟨Projective.factorThru x a, Projective.factorThru_comp x a⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hc.trans he.symm)).mpr sur

/-- For a connected fiber the kernel of its connected quotient has no
invariants. This also rules out nonzero quotients of that kernel that
are modules over the Lagrangian quotient. -/
theorem isZero_of_connected (t : BraidingTwist C) {A J : C}
    (hA : t.θ.hom.app A = 𝟙 A) (hc : Module.finrank k (𝟙_ C ⟶ A) = 1)
    (a : A ⟶ E) [Epi a] (j : J ⟶ A) [Mono j] (hj : j ≫ a = 0)
    (M : RightModules E) (p : J ⟶ M.A) [Epi p] : IsZero M.A := by
  apply isZero_of_quotient k E nd lag t hA a j _ M p
  have inj := injective_invariants k E hc lag.1.2 a
  intro g
  apply (cancel_mono j).mp
  apply inj
  change (g ≫ j) ≫ a = (0 ≫ j) ≫ a
  rw [Category.assoc, hj, comp_zero, zero_comp, zero_comp]

end General

section Product
universe u
open DeligneTensorProduct
variable (k : Type u) [Field k] [IsAlgClosed k]
    {M K : Type (u+1)} [Category.{u} M] [Category.{u} K]
    [FusionCategory k M] [FusionCategory k K]
    (T : DeligneTensorProduct.{u,u+1} k M M K)

/-- The object of generators of color `i`. Reversing the braiding on
the second copy leaves its underlying fusion category unchanged. -/
noncomputable def color (i : SimpleClass M) : K :=
  T.tensor.obj.obj (i.rep, (i.repᘁ : M))

/-- Distinct colors give distinct simple objects. -/
theorem colors_simple :
    (∀ i, Simple (color k T i)) ∧
      ∀ i j, i ≠ j → ∀ g : color k T i ⟶ color k T j, g = 0 := by
  let c := labelEquiv k M
  let s := split_of_isAlgClosed M k
  let h := IsMultifusionCategory.semisimple (C := M) k
  let b := simpleEquiv c c s s h h T
  let a (i : SimpleClass M) := (c.symm i, c.symm (fusionDualClass k i))
  let e (i : SimpleClass M) : (b (a i)).rep ≅ color k T i := by
    let d := fusionDualClass k i
    let := simple_rightDual k i.rep
    let x : (c (c.symm i)).rep ≅ i.rep :=
      eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply i))
    let y : (c (c.symm d)).rep ≅ (i.repᘁ : M) :=
      eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply d)) ≪≫
        SimpleClass.repOfIso (i.repᘁ : M)
    exact simpleEquivRepIso c c s s h h T (a i) ≪≫ T.tensor.obj.mapIso (x.prod y)
  refine ⟨fun i => Simple.of_iso (e i).symm, ?_⟩
  intro i j ij g
  by_contra nz
  have ne : (e i).hom ≫ g ≠ 0 := fun hz => nz (by simpa using (e i).inv ≫= hz)
  have he := SimpleClass.eq_of_nonzero_to_iso_rep (e j).symm _ ne
  exact ij (c.symm.injective (congrArg Prod.fst (b.injective he)))

/-- Survival on every color gives a monomorphism out of the whole
degree-one sum. -/
theorem mono_of_colors [Fintype (SimpleClass M)] {E : K} (f : (⨁ color k T) ⟶ E)
    (hf : ∀ i, biproduct.ι (color k T) i ≫ f ≠ 0) : Mono f := by
  obtain ⟨sim, sep⟩ := colors_simple k T
  let (i : SimpleClass M) : Projective (color k T i) := FusionCategory.projective k _
  let (i : SimpleClass M) : Injective (color k T i) := injective_of_projective _
  let (i : SimpleClass M) : Mono (biproduct.ι (color k T) i ≫ f) :=
    mono_of_nonzero_from_simple (hf i)
  let p (i : SimpleClass M) := Injective.factorThru (𝟙 _) (biproduct.ι (color k T) i ≫ f)
  suffices f ≫ biproduct.lift p = 𝟙 _ from mono_of_mono_fac this
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  rw [Category.comp_id, Category.assoc, Category.assoc, biproduct.lift_π, ← Category.assoc]
  by_cases h : i = j
  · subst j
    rw [biproduct.ι_π_self]
    exact Injective.comp_factorThru ..
  · rw [biproduct.ι_π_ne _ h]
    exact sep i j h _

/-- The squared dimension of the sum of the diagonal pairs is that of
the whole product, independently of the choice of product braiding. -/
theorem colors_dimension [T.tensor.obj.Monoidal] [Fintype (SimpleClass M)] :
    fusionFPDim k (⨁ color k T) ^ 2 = fusionGlobalFPDim (C := K) k := by
  rw [fusionFPDim_biproduct, DeligneTensorProduct.globalFPDim T, ← sq,
      fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass M))]
  simp only [color, RightExactBilinearFunctor.fpDim_obj, fusionFPDim_dual_rep,
    Equiv.refl_apply, sq]

/-- In the product with the reverse braided category, the colorwise
nonvanishing condition suffices for the full Lagrangian conclusion. -/
theorem isIso_and_lagrangian_of_colors [T.tensor.obj.Monoidal] [Fintype (SimpleClass M)]
    [CharZero k] [BraidedCategory K] (E : K) [MonObj E]
    (he : IsConnectedEtaleAlgebraObject k E) (nd : IsMugerNondegenerate K)
    (f : (⨁ color k T) ⟶ E) (hf : ∀ i, biproduct.ι (color k T) i ≫ f ≠ 0) :
    IsIso f ∧ IsLagrangianAlgebra k E := by
  let := mono_of_colors k T f hf
  exact isIso_and_lagrangian k E he nd f (colors_dimension k T)

end Product

section Reverse
open DeligneTensorProduct
attribute [local instance] fusionProductCategory
universe u

/-- Braiding of the product with the two input instances made explicit. -/
noncomputable abbrev productBraid (k : Type u) [Field k] [IsAlgClosed k]
    (M N : Type (u+1)) [Category.{u} M] [Category.{u} N]
    [BraidedFusionCategory k M] [BraidedFusionCategory k N] :
    BraidedCategory (FusionProduct k M N) := inferInstance

variable (k : Type u) [Field k] [IsAlgClosed k]
    (M : Type (u+1)) [Category.{u} M] [BraidedFusionCategory k M]

local notation "P" => FusionProduct k M M

/-- The braiding on the matrix model of `M ⊠ Mʳᵉᵛ`. -/
@[instance_reducible] noncomputable def reverseProductBraiding : BraidedCategory P :=
  @productBraid k _ _ M M _ _ _
    (@BraidedFusionCategory.ofExisting k _ M _ _ (reverseBraiding M))

attribute [local instance] reverseProductBraiding

/-- Nondegeneracy of the modular input supplies the needed
nondegeneracy of the ambient category. -/
theorem reverseProduct_nondegenerate (nd : IsMugerNondegenerate M) :
    IsMugerNondegenerate P := by
  have hr := nondegenerate_reverse nd
  exact @fusionProduct_nondegenerate k _ _ M M _ _ _
    (@BraidedFusionCategory.ofExisting k _ M _ _ (reverseBraiding M)) nd hr

/-- The Lagrangian step in the concrete product `M ⊠ Mʳᵉᵛ`. -/
theorem reverseProduct_lagrangian [CharZero k] [Fintype (SimpleClass M)]
    (nd : IsMugerNondegenerate M) (E : P) [MonObj E]
    (he : IsConnectedEtaleAlgebraObject k E)
    (f : (⨁ color k (ofFusion k M M)) ⟶ E)
    (hf : ∀ i, biproduct.ι (color k (ofFusion k M M)) i ≫ f ≠ 0) :
    IsIso f ∧ IsLagrangianAlgebra k E :=
  isIso_and_lagrangian_of_colors k (ofFusion k M M) E he
    (reverseProduct_nondegenerate k M nd) f hf

end Reverse

end CatLib.Frobenius.FullFiber
