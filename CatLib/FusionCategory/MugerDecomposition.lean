/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:18:48 +08:00
-/
module

public import CatLib.FusionCategory.MugerGeneration
public import CatLib.FusionCategory.Center.NondegenerateFusion
public import CatLib.FusionCategory.SubcategoryProduct
public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import CatLib.CategoryTheory.Monoidal.BraidedProduct
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Müger decomposition

Tensor multiplication exhibits a braided fusion category as the Deligne
product of a nondegenerate fusion subcategory and its centralizer.
See EGNO, *Tensor Categories*, Theorem 8.21.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped Classical
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) (nd : IsMugerNondegenerate S.Category)

/-- Multiplication on the subcategory and its centralizer. -/
abbrev multiplication : S.Category × S.centralizer.Category ⥤ C :=
  S.property.ι.prod S.centralizer.property.ι ⋙ tensor C

include nd in
theorem simple_multiplication (a : SimpleClass S.Category) (b : SimpleClass S.centralizer.Category) :
    Simple (a.rep.obj ⊗ b.rep.obj) := by
  let := S.simple_underlying a.rep
  let := S.centralizer.simple_underlying b.rep
  exact simple_tensorProduct (eq_unit_of_mem_centralizer nd) a.rep.property b.rep.property

/-- The simple class of a product of simples from the two factors. -/
def multiplicationLabel (p : SimpleClass S.Category × SimpleClass S.centralizer.Category) : SimpleClass C :=
  @SimpleClass.of _ _ _ _ (S.simple_multiplication nd p.1 p.2)

/-- The representative of a product label is isomorphic to the actual tensor product. -/
def multiplicationRepIso (a : SimpleClass S.Category) (b : SimpleClass S.centralizer.Category) :
    (S.multiplicationLabel nd (a,b)).rep ≅ a.rep.obj ⊗ b.rep.obj :=
  @SimpleClass.repOfIso _ _ _ _ (S.simple_multiplication nd a b)

theorem multiplicationLabel_injective : Function.Injective (S.multiplicationLabel nd) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  let e := (S.multiplicationRepIso nd a b).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
    S.multiplicationRepIso nd c d
  let := S.simple_underlying a.rep
  let := S.simple_underlying c.rep
  let := S.centralizer.simple_underlying b.rep
  let := S.centralizer.simple_underlying d.rep
  let := S.simple_multiplication nd a b
  have nz : 0 < Module.finrank k (a.rep.obj ⊗ b.rep.obj ⟶ c.rep.obj ⊗ d.rep.obj) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e.hom, fun z => id_nonzero _ (by rw [← e.hom_inv_id, z, zero_comp])⟩
  rw [tensorProduct_hom_finrank (eq_unit_of_mem_centralizer nd)
    a.rep.property b.rep.property c.rep.property d.rep.property] at nz
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right nz)
  obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left nz)
  let := isIso_of_hom_simple hf
  let := isIso_of_hom_simple hg
  apply Prod.ext
  · simpa using SimpleClass.of_eq_iff.mpr ⟨S.property.isoMk (X := a.rep) (Y := c.rep) (asIso f).symm⟩
  · simpa using SimpleClass.of_eq_iff.mpr ⟨S.centralizer.property.isoMk (X := b.rep) (Y := d.rep) (asIso g)⟩

section
attribute [local instance] FusionCenter.centerRigid fusionCategory
variable [IsFusionCategory k (Center S.Category)]

/-- Every ambient simple is uniquely the product of one simple from each factor. -/
def multiplicationEquivOfCenter : SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C := by
  apply Equiv.ofBijective (S.multiplicationLabel nd)
  refine ⟨S.multiplicationLabel_injective nd, ?_⟩
  intro x
  obtain ⟨a,i,hi,f,hf⟩ := S.exists_map_to_centralizer_product_of_center nd x.rep (id_nonzero _)
  let B : S.centralizer.Category := ⟨ᘁi.rep, S.centralizer.leftDual_mem ((S.centralizer.simple_rep i).mpr hi)⟩
  let : Simple B.obj := (simple_duals_of_semisimple k i.rep
    (IsMultifusionCategory.semisimple (k := k) _) (IsMultifusionCategory.semisimple (k := k) _)).1
  let : S.centralizer.property.ι.PreservesMonomorphisms :=
    S.centralizer.property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Simple B := @Functor.simple_of_simple_obj _ _ _ _ _ _ S.centralizer.property.ι _ _ _ _ B
    (inferInstanceAs (Simple B.obj))
  let b := SimpleClass.of B
  let w := (β_ B.obj a.rep.obj) ≪≫ whiskerLeftIso a.rep.obj
    (S.centralizer.property.ι.mapIso (SimpleClass.repOfIso B)).symm
  let g : x.rep ⟶ a.rep.obj ⊗ b.rep.obj := f ≫ w.hom
  have hg : g ≠ 0 := fun z => hf ((cancel_mono w.hom).mp (z.trans zero_comp.symm))
  let := S.simple_multiplication nd a b
  let := isIso_of_hom_simple hg
  refine ⟨(a,b), ?_⟩
  exact (S.multiplicationLabel nd (a,b)).of_rep.symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨S.multiplicationRepIso nd a b ≪≫ (asIso g).symm⟩).trans x.of_rep)

end

/-- Every ambient simple is uniquely the product of one simple from each factor. -/
def multiplicationEquiv [CharZero k] : SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C := by
  let := S.fusionCategory
  let := fusionCategory_center k S.Category
  exact S.multiplicationEquivOfCenter nd

end CatLib.ClosedSimpleClasses

namespace CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- Tensor multiplication is braided for the componentwise braiding on the two factors. -/
@[instance_reducible] def multiplicationBraided : S.multiplication.Braided where
  toMonoidal := inferInstance
  braided X Y := by
    have h := (congrFun (centralizerClasses_property k S.property) Y.2.obj).mp Y.2.property X.1.obj X.1.property
    have eq := tensorμ_braiding_of_centralizes X.1.obj X.2.obj Y.1.obj Y.2.obj ((centralizes_iff_braiding ..).mp h)
    change (tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) =
      (β_ _ _).hom ≫ tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp only [id_tensorHom_id, Category.comp_id]
    exact eq

/-- Tensor multiplication restricted to the two full fusion subcategories is separately
linear and right exact. -/
def multiplicationBilinear : RightExactBilinearFunctor k S.Category S.centralizer.Category C := by
  let (X : S.Category) : Projective X := FusionCategory.projective k X
  let (X : S.centralizer.Category) : Projective X := FusionCategory.projective k X
  refine ⟨S.multiplication, ?_, ?_⟩
  · intro Y
    let H := Prod.sectL S.Category Y ⋙ S.multiplication
    let : H.Additive := ⟨by
      intro A B f g
      change (f.hom + g.hom) ⊗ₘ 𝟙 Y.obj = (f.hom ⊗ₘ 𝟙 Y.obj) + (g.hom ⊗ₘ 𝟙 Y.obj)
      simp⟩
    let : H.Linear k := ⟨by
      intro A B f r
      change (r • f.hom) ⊗ₘ 𝟙 Y.obj = r • (f.hom ⊗ₘ 𝟙 Y.obj)
      simp⟩
    exact ⟨(exact_of_all_projective H).2, inferInstanceAs (H.Linear k)⟩
  · intro X
    let H := Prod.sectR X S.centralizer.Category ⋙ S.multiplication
    let : H.Additive := ⟨by
      intro A B f g
      change 𝟙 X.obj ⊗ₘ (f.hom + g.hom) = (𝟙 X.obj ⊗ₘ f.hom) + (𝟙 X.obj ⊗ₘ g.hom)
      simp⟩
    let : H.Linear k := ⟨by
      intro A B f r
      change 𝟙 X.obj ⊗ₘ (r • f.hom) = r • (𝟙 X.obj ⊗ₘ f.hom)
      simp⟩
    exact ⟨(exact_of_all_projective H).2, inferInstanceAs (H.Linear k)⟩

/-- In the universes of the Deligne product, the finite tensor category
criterion removes the characteristic restriction on the simple labels. -/
def multiplicationEquivOver (nd : IsMugerNondegenerate S.Category) :
    SimpleClass S.Category × SimpleClass S.centralizer.Category ≃ SimpleClass C := by
  let := BraidedFusionCategory.ofExisting k S.Category
  let := fusionCategory_center_of_nondegenerate k nd
  exact S.multiplicationEquivOfCenter nd

variable (nd : IsMugerNondegenerate S.Category)
  {Q : Type (u+1)} [CategoryTheory.Category.{u} Q] [Abelian Q] [Linear k Q]
  (T : DeligneTensorProduct.{u,u+1} k S.Category S.centralizer.Category Q)

include nd in
/-- The functor on the Deligne product induced by tensor multiplication is an equivalence. -/
theorem isEquivalence_multiplicationLift : (T.lift S.multiplicationBilinear).obj.IsEquivalence := by
  let a := DeligneTensorProduct.labelEquiv k S.Category
  let b := DeligneTensorProduct.labelEquiv k S.centralizer.Category
  exact T.isEquivalence_lift_of_simplePairs S.multiplicationBilinear a b
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) ((a.prodCongr b).trans (S.multiplicationEquivOver nd))
    (fun i j => (S.multiplicationRepIso nd (a i) (b j)).symm)

/-- The categorical equivalence induced by multiplication. -/
def decomposition : Q ≌ C :=
  letI := S.isEquivalence_multiplicationLift nd T
  (T.lift S.multiplicationBilinear).obj.asEquivalence

/-- The Deligne product equipped with the tensor structure induced by multiplication. -/
abbrev DecompositionProduct := Monoidal.Transported (S.decomposition nd T).symm

/-- Müger decomposition as a braided equivalence. -/
abbrev braidedDecomposition : S.DecompositionProduct nd T ≌ C :=
  (Monoidal.equivalenceTransported (S.decomposition nd T).symm).symm

instance : (S.braidedDecomposition nd T).functor.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (S.decomposition nd T).symm).inverse.Braided
instance : (S.braidedDecomposition nd T).inverse.Braided :=
  inferInstanceAs (Monoidal.equivalenceTransported (S.decomposition nd T).symm).functor.Braided

/-- The exterior bifunctor into the monoidal Deligne model. -/
abbrev decompositionExterior : S.Category × S.centralizer.Category ⥤ S.DecompositionProduct nd T := T.tensor.obj

/-- Composing the exterior bifunctor with the equivalence gives tensor multiplication. -/
def decompositionIso : S.decompositionExterior nd T ⋙ (S.braidedDecomposition nd T).functor ≅ S.multiplication :=
  T.liftIso S.multiplicationBilinear

attribute [local instance] multiplicationBraided

/-- The exterior product is braided for the original componentwise tensor and braiding. -/
@[instance_reducible] def decompositionExteriorBraided : (S.decompositionExterior nd T).Braided := by
  let i : S.multiplication ⋙ (S.braidedDecomposition nd T).inverse ≅ S.decompositionExterior nd T :=
    Functor.isoWhiskerRight (S.decompositionIso nd T).symm _ ≪≫
      Functor.isoWhiskerLeft T.tensor.obj (S.decomposition nd T).unitIso.symm
  let := Functor.Monoidal.transport i
  let := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let h := Functor.LaxBraided.ofNatIso i
  exact { braided := h.braided }

end CatLib.ClosedSimpleClasses
