/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:08:43 +08:00
-/
module

public import CatLib.FusionCategory.Morita.DeligneIndecomposable
public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.TensorCategory.Module.BlockPair

/-! # Diagonal blocks of a Deligne product

Projecting on the left and on the right by the exterior product of
two unit summands converts a decomposition into pure tensors into a
decomposition on the diagonal blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits Functor.Monoidal CategoryTheory.Semisimple
open TensorCategory
open scoped CategoryTheory.Prod CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe v
variable (k : Type*) [Field k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    {U : C} {V : D} (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ D))

/-- The sandwich by a unit summand is supported on its diagonal block. -/
def projectBlock (X : C) : Block u u :=
  ⟨U ⊗ X ⊗ U, tensor_mem_block u u (unit_row k u)
    (columnClosed u X U (columnUnit k u).property)⟩

variable {k} {J : C × D ⥤ E} [J.Monoidal] (h : IsDeligneProduct k J)
local notation "p" => pairUnit J u v

include h in
theorem pair_decomposition (Z : Block p p) :
    Nonempty (Decomposition (blockPair J u v).obj Z) := by
  obtain ⟨d⟩ := h.decomposition Z.obj
  let F := tensorRight (J.obj (U,V)) ⋙ tensorLeft (J.obj (U,V))
  let e : F.obj Z.obj ≅ Z.obj :=
    whiskerLeftIso (J.obj (U,V)) (columnIso p ⟨Z.obj, Z.property.2⟩) ≪≫ rowIso p p Z
  let t (i : Fin d.n) := (projectBlock k u (d.idx i).1, projectBlock k v (d.idx i).2)
  let a (i : Fin d.n) : F.obj (J.obj (d.idx i)) ≅ ((blockPair J u v).obj (t i)).obj :=
    whiskerLeftIso (J.obj (U,V)) (μIso J (d.idx i) (U,V)) ≪≫ μIso J (U,V) (d.idx i ⊗ (U,V))
  refine ⟨⟨d.n, t, fun i => (block p p).homMk ((a i).inv ≫ F.map (d.ι i) ≫ e.hom),
    fun i => (block p p).homMk (e.inv ≫ F.map (d.π i) ≫ (a i).hom), ?_, ?_, ?_⟩⟩
  · intro i
    apply (block p p).hom_ext
    change ((a i).inv ≫ F.map (d.ι i) ≫ e.hom) ≫ (e.inv ≫ F.map (d.π i) ≫ (a i).hom) = 𝟙 _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp_assoc,
      d.ι_π, F.map_id, Category.id_comp, Iso.inv_hom_id]
  · intro i j hij
    apply (block p p).hom_ext
    change ((a i).inv ≫ F.map (d.ι i) ≫ e.hom) ≫ (e.inv ≫ F.map (d.π j) ≫ (a j).hom) = 0
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp_assoc, d.ι_π_ne i j hij,
      F.map_zero, zero_comp, comp_zero]
  · apply (block p p).ι.map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    change (∑ i, (e.inv ≫ F.map (d.π i) ≫ (a i).hom) ≫
      (a i).inv ≫ F.map (d.ι i) ≫ e.hom) = 𝟙 Z.obj
    simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      Iso.hom_inv_id_assoc, Category.id_comp, Iso.inv_hom_id] using
      congrArg (fun f => e.inv ≫ f ≫ e.hom) (d.sum_map_π_comp_map_ι F)

variable [IsAlgClosed k] [Simple U] [Simple V]

include h in
/-- The restriction to the diagonal blocks exhibits their Deligne product. -/
theorem isDeligneProduct_blockPair :
    letI : Simple (J.obj (U,V)) := by
      let := AdmitsMultifusion.ofExisting k C
      let := AdmitsMultifusion.ofExisting k D
      exact h.simple_obj inferInstance inferInstance
    letI := blockFusion k u
    letI := blockFusion k v
    letI := blockFusion k p
    IsDeligneProduct k (blockPair J u v) := by
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k D
  let : Simple (J.obj (U,V)) := h.simple_obj inferInstance inferInstance
  let := blockFusion k u
  let := blockFusion k v
  let := blockFusion k p
  refine ⟨inferInstance, ?_, ?_⟩
  · intro X X' Y Y'
    obtain ⟨e, he⟩ := h.exists_homEquiv X.obj X'.obj Y.obj Y'.obj
    refine ⟨(TensorProduct.congr (InducedCategory.homLinearEquiv (R := k))
      (InducedCategory.homLinearEquiv (R := k))).trans
        (e.trans (InducedCategory.homLinearEquiv (F := ObjectProperty.FullSubcategory.obj) (R := k) (X := (blockPair J u v).obj (X,Y)) (Y := (blockPair J u v).obj (X',Y'))).symm), fun f g => ?_⟩
    exact (block p p).hom_ext (he f.hom g.hom)
  · intro Z
    obtain ⟨d⟩ := pair_decomposition u v h Z
    obtain ⟨b,r,s⟩ := d.exists_bicone
    exact ⟨d.n, fun i => (d.idx i).1, fun i => (d.idx i).2, b, s, ⟨eqToIso r⟩⟩

end CatLib.BlockMorita
