/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:47:51 +08:00
-/
module

public import CatLib.TensorCategory.DeligneRigid
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength

/-! # Fusion structures on an arbitrary Deligne product (EGNO 4.6.2)

A map onto a simple exterior pair is covered by an exterior product of
epimorphisms. The two component maps split in the semisimple factors, so
the original epimorphism splits. This works without any prior choice of
projectives or a matrix model in the product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
universe v l

namespace DeligneTensorProduct
variable {k : Type l} [Field k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type (max (v+1) l)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [RigidCategory D]

variable [LocallyFinite k P] (c : IsSplit k C)
local notation "J" => T.tensor.obj

section
variable [IsMultifusionCategory k C] [IsMultifusionCategory k D]
include T c

/-- Every short exact sequence with simple quotient has a section. -/
theorem semisimple_of_multifusion (Z : P) : IsFiniteSemisimple Z := by
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) Z)
  intro S hs simple
  have := hs.epi_g
  obtain ⟨X,Y,sX,sY,⟨i⟩⟩ := T.exists_iso_simple_pair c S.X₃
  have ne : S.g ≫ i.inv ≠ 0 := by
    intro e
    exact id_nonzero S.X₃ ((cancel_epi S.g).mp (by
      rw [Category.comp_id, comp_zero, ← Category.comp_id S.g, ← i.inv_hom_id,
        ← Category.assoc, e, zero_comp]))
  obtain ⟨U,V,x,y,a,ex,ey,h⟩ := T.exists_epi_pair_factor c (S.g ≫ i.inv) ne
  have := (IsMultifusionCategory.semisimple (k := k) U).isSplitEpi x
  have := (IsMultifusionCategory.semisimple (k := k) V).isSplitEpi y
  refine ⟨ShortComplex.Splitting.ofExactOfSection S hs.exact
    (i.inv ≫ (J).map (section_ x ×ₘ section_ y) ≫ a) ?_ hs.mono_f⟩
  apply (cancel_mono i.inv).mp
  simp only [Category.assoc, h, ← Functor.map_comp]
  rw [show (section_ x ×ₘ section_ y) ≫ (x ×ₘ y) = 𝟙 (X,Y) from
    Prod.ext (IsSplitEpi.id x) (IsSplitEpi.id y), (J).map_id, Category.comp_id, Category.id_comp]

omit [LocallyFinite k P] in
/-- The simple classes of a product of multifusion categories form a finite set. -/
theorem finite_product_simples : Finite (SimpleClass P) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let s (p : SimpleClass C × SimpleClass D) :=
    @SimpleClass.of P _ _ ((J).obj (p.1.rep,p.2.rep)) (T.simple_pair c _ _)
  apply Finite.of_surjective s
  intro z
  obtain ⟨X,Y,sX,sY,⟨e⟩⟩ := T.exists_iso_simple_pair c z.rep
  have := T.simple_pair c (SimpleClass.of X).rep (SimpleClass.of Y).rep
  refine ⟨(SimpleClass.of X,SimpleClass.of Y), ?_⟩
  exact (SimpleClass.of_eq_iff.mpr ⟨(J).mapIso
    ((SimpleClass.repOfIso X).prod (SimpleClass.repOfIso Y)) ≪≫ e⟩).trans (SimpleClass.of_rep z)

/-- EGNO 4.6.2. The componentwise Deligne structure is multifusion. -/
theorem productMultifusion :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid c
    IsMultifusionCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid c
  let := T.productMultitensor c
  let := T.finite_product_simples c
  exact IsMultifusionCategory.ofSemisimple k P (T.semisimple_of_multifusion c)

end

/-- EGNO 4.6.2. If the units of the factors are simple with scalar
endomorphisms, the Deligne product is fusion. -/
theorem productFusion [IsFusionCategory k C] [IsFusionCategory k D] :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    letI := T.productRigid c
    IsFusionCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid c
  let := T.productMultifusion c
  let := T.productTensor c
  exact {}

end DeligneTensorProduct
end CatLib
