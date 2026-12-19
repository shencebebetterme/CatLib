/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:51:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DualYonedaMaps
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # The finite vector dual as the opposite category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
set_option backward.isDefEq.respectTransparency false

variable (k C)

/-- Dualizing the linear Yoneda embedding reverses arrows. -/
def probes : Cᵒᵖ ⥤ C ⥤ ModuleCat.{v} k where
  obj X := probe k X.unop
  map f := probeMap k f.unop
  map_id X := by
    ext b φ
    apply LinearMap.ext
    intro g
    exact congrArg (show Module.Dual k (b ⟶ X.unop) from φ) (Category.comp_id g)
  map_comp {X Y Z} f g := by
    ext b φ
    apply LinearMap.ext
    intro h
    exact congrArg (show Module.Dual k (b ⟶ X.unop) from φ)
      (Category.assoc h g.unop f.unop).symm

instance probes_linear : (probes k C).Linear k where
  map_smul {X Y} f r := by
    ext b φ
    apply LinearMap.ext
    intro g
    change (show Module.Dual k (b ⟶ X.unop) from φ) (g ≫ (r • f.unop)) =
      r • (show Module.Dual k (b ⟶ X.unop) from φ) (g ≫ f.unop)
    rw [Linear.comp_smul,map_smul]

instance probes_colimits : PreservesFiniteColimits (probes k C) := by
  apply preservesFiniteColimits_of_evaluation
  intro b
  let H := (linearCoyoneda k C).obj (op b)
  let : PreservesFiniteLimits (H ⋙ forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op b)))
  let : PreservesFiniteLimits H :=
    preservesFiniteLimits_of_reflects_of_preserves H (forget (ModuleCat.{v} k))
  let := preservesFiniteColimits_op H
  let (M : (ModuleCat.{v} k)ᵒᵖ) : Projective M :=
    Injective.injective_iff_projective_op.mp (DeligneTensorProduct.vector_injective M.unop)
  let : PreservesFiniteColimits (dualize k) := (exact_of_all_projective _).2
  exact inferInstanceAs (PreservesFiniteColimits (H.op ⋙ dualize k))

variable [FiniteAbelianCategory k C]

def dualYoneda : Cᵒᵖ ⥤ FiniteVectorDual k C :=
  (finiteValues k C).lift
    ((rightExactLinear k C (ModuleCat.{v} k)).lift (probes k C) (fun X => probe_exact X.unop))
    (fun X b => inferInstanceAs (FiniteDimensional k (Module.Dual k (b ⟶ X.unop))))

instance dualYoneda_equivalence : (dualYoneda k C).IsEquivalence where
  faithful := by
    constructor
    intro X Y f g h
    apply Quiver.Hom.unop_inj
    apply (probeMap_bijective (k := k) X.unop Y.unop).injective
    exact congrArg (fun t => InducedCategory.Hom.hom (InducedCategory.Hom.hom t)) h
  full := by
    constructor
    intro X Y f
    obtain ⟨g,h⟩ := (probeMap_bijective (k := k) X.unop Y.unop).surjective f.hom.hom
    exact ⟨g.op,ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)⟩
  essSurj := by
    constructor
    intro F
    obtain ⟨Z,⟨e⟩⟩ := represent F
    exact ⟨op Z,⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e.symm)⟩⟩
end CatLib.FiniteVectorDual
