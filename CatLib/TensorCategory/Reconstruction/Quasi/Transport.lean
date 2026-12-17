/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:39:24 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessNormalized
public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorIso
public import CatLib.TensorCategory.Reconstruction.Invariance

/-! # Changing the source of a quasi-fiber functor (EGNO 5.12.7) -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiFiberStructure

open CategoryTheory Limits MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    {F : C ⥤ ModuleCat.{w} k} {G : D ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]

/-- Pull the quasi-fiber functor back along a linear monoidal equivalence. -/
def precomp : QuasiFiberStructure k (E.functor ⋙ G) where
  base := by
    let := K.base.linear
    let := K.base.faithful
    let := K.base.preservesFiniteLimits
    let := K.base.preservesFiniteColimits
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun X =>
      K.base.finite (E.functor.obj X)⟩
  unitIso := K.unitIso ≪≫ G.mapIso (εIso E.functor)
  tensorIso := Functor.isoWhiskerLeft (E.functor.prod E.functor) K.tensorIso ≪≫
    Functor.isoWhiskerRight (μNatIso E.functor) G

theorem precomp_isNormalized (hK : K.IsNormalized) : (K.precomp E).IsNormalized := by
  constructor
  · intro X
    let Y := E.functor.obj X
    change (K.unitIso.hom ≫ G.map (ε E.functor)) ▷ G.obj Y ≫
      (K.tensorIso.app (E.functor.obj (𝟙_ C), Y)).hom ≫
        G.map (μ E.functor (𝟙_ C) X) ≫ G.map (E.functor.map (λ_ X).hom) = _
    rw [comp_whiskerRight, Category.assoc, ← tensorHom_id (G.map _) _, ← G.map_id,
      FiberEnd.quasiTensorIso_naturality_assoc, tensorHom_id,
      ← G.map_comp, ← G.map_comp, ← left_unitality]
    exact hK.1 Y
  · intro X
    let Y := E.functor.obj X
    change G.obj Y ◁ (K.unitIso.hom ≫ G.map (ε E.functor)) ≫
      (K.tensorIso.app (Y, E.functor.obj (𝟙_ C))).hom ≫
        G.map (μ E.functor X (𝟙_ C)) ≫ G.map (E.functor.map (ρ_ X).hom) = _
    rw [whiskerLeft_comp, Category.assoc, ← id_tensorHom _ (G.map _), ← G.map_id,
      FiberEnd.quasiTensorIso_naturality_assoc, id_tensorHom,
      ← G.map_comp, ← G.map_comp, ← right_unitality]
    exact hK.2 Y

end CatLib.QuasiFiberStructure
