/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:18:45 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Columns
public import CatLib.TensorCategory.Crossed.Gauging.Equivariantization

/-! # The marked square of a de-equivariantized functor

Under the two comparison equivalences the original functor is the
equivariantization of its change of scalars. The comparison respects
the given isomorphism on Rep(G), even for non-invertible functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked.Hom

open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
open FiniteGroupRepresentations GaloisAlgebra Deequivariantization
open Functor.LaxMonoidal EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]
    {X Y : Marked.{v,w} k G} (F : X ⟶ Y) (P : X.Reduction) (Q : Y.Reduction)

local notation "U" => X.inclusion
local notation "W" => Y.inclusion
local notation "T" => F.toFunctor
local notation "ρ" => X.translations
local notation "σ" => Y.translations

/-- Regauging the descended functor realizes the given marked square. -/
def descentIso :
    F ≫ Q.regauge ≅ P.regauge ≫ Crossed.gaugedHom (F.descend P Q) := by
  let : PreservesFiniteColimits (T) := (Semisimple.exact_of_semisimple
    (IsMultifusionCategory.semisimple k) (T)).2
  let e := braidedBaseChange (F := T) F.functionIso
  have h : e.Intertwines ρ σ := F.translation
  refine Marked.isoMk (e.descentComparison ρ σ h) (e.descentComparison_monoidal ρ σ h) ?_
  intro V
  erw [Hom.comp_square, Hom.comp_square]
  apply EquivariantObject.Hom.ext
  apply FiniteCopower.hom_ext k
  intro v
  let J := (F.descend P Q).toModuleFunctor
  let : J.toFunctor.Monoidal := (F.descend P Q).monoidal
  let : J.toFunctor.Additive := (F.descend P Q).additive
  let : J.toFunctor.Linear k := (F.descend P Q).kLinear
  change FiniteCopower.ι k V (𝟙_ Y.Fiber) v ≫
      ((Q.regauge.square.hom.app V).hom ≫ (Q.regauge.toFunctor.map (F.square.hom.app V)).hom) ≫
        (e.freeIso ((U).obj V)).hom =
    FiniteCopower.ι k V (𝟙_ Y.Fiber) v ≫ (RegularRep.comparisonBase J V).hom ≫
      J.toFunctor.map (P.regauge.square.hom.app V).hom
  erw [Category.assoc, Q.regauge_column_assoc, RegularRep.ι_comparisonBase_assoc,
    ← J.toFunctor.map_comp, P.regauge_column]
  apply Monad.Algebra.Hom.ext
  exact F.change_column V v

end CatLib.Gauging.Marked.Hom
