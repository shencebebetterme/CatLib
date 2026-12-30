/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:05:35 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.TensorCategory.Deligne.Map

/-! # Equivalences of Deligne products

The explicit componentwise map of matrices preserves the universal
exterior bifunctors by monoidal natural isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {A B C D : Type (u+1)}
  [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
  [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]

/-- The matrix functor intertwines the universal exterior products. -/
def ofFusionMapIso (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive]
    [F.Linear k] [G.Linear k] [F.Monoidal] [G.Monoidal] :
    (ofFusion k A B).tensor.obj ⋙ matrixMap k F G ≅
      F.prod G ⋙ (ofFusion k C D).tensor.obj :=
  Functor.isoWhiskerRight (ofFusionExteriorIso k A B) (matrixMap k F G) ≪≫
    matrixMapIso k F G ≪≫
    Functor.isoWhiskerLeft (F.prod G) (ofFusionExteriorIso k C D).symm

instance (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive]
    [F.Linear k] [G.Linear k] [F.Monoidal] [G.Monoidal] :
    (ofFusionMapIso (k := k) F G).hom.IsMonoidal := by
  simp only [ofFusionMapIso,Iso.trans_hom,Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,
    Iso.symm_hom]
  infer_instance

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]

/-- The lifted equivalence acts on pure pairs by the two input equivalences. -/
theorem braidedCongr_exterior (e : A ≌ C) (f : B ≌ D)
    [e.functor.Braided] [e.functor.Additive] [e.functor.Linear k]
    [f.functor.Braided] [f.functor.Additive] [f.functor.Linear k] :
    ∃ E : LinearBraidedEquivalence k (FusionProduct k A B) (FusionProduct k C D),
      Nonempty ((ofFusion k A B).tensor.obj ⋙ E.equiv.functor ≅
        e.functor.prod f.functor ⋙ (ofFusion k C D).tensor.obj) := by
  let p : LinearBraidedEquivalence k A C := { equiv := e }
  let q : LinearBraidedEquivalence k B D := { equiv := f }
  exact ⟨braidedProduct p q, ⟨ofFusionMapIso (k := k) e.functor f.functor⟩⟩

end CatLib.DeligneTensorProduct
