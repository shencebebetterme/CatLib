/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:16:29 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Perfect
public import CatLib.TensorCategory.ExactSequence.Centrality.Regular
public import CatLib.TensorCategory.ExactSequence.Centrality.Split
public import CatLib.TensorCategory.ExactSequence.Centrality.Separable
public import CatLib.TensorCategory.ExactSequence.Central.Reconstruction
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal
public import CatLib.TensorCategory.Deequivariantization.Effective

/-! # Central functors as equivariantizations in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open scoped CentralMonObj
open GaloisAlgebra
universe v

namespace KernelOrbit
variable {k : Type*} [Field k] {C D G H : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [Group G] [Group H]

def reindex (r : KernelOrbit k F G) (i : G ≃* H) : KernelOrbit k F H where
  move g := r.move (i.symm g)
  one {X} x p := by rw [map_one,r.one]
  mul g h {X} x p := by rw [map_mul,r.mul]
  natural g {X Y} := r.natural (i.symm g) (X := X) (Y := Y)
  unit g := r.unit (i.symm g)
  tensor g {X Y} := r.tensor (i.symm g) (X := X) (Y := Y)
  P := r.P
  trivial := r.trivial
  point := r.point
  represents := r.represents
  basis := r.basis.reindex i.toEquiv
  orbit g := (r.basis.reindex_apply _ g).trans (r.orbit _)

end KernelOrbit

namespace TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R : D ⥤ C} (b : F ⊣ R)
local notation "B" => inducedUnitAlgebra b
local notation "A" => Mon.X (B)
local notation "M" => RightModules (A)
local notation "K" => modules b

variable {G : Type} [Group G] (t : G →* End (inducedUnitAlgebra b)) [IsCentralAction (inducedUnitAlgebra b) t]
local notation "J" => GaloisAlgebra.comparison (B) t

/-- The equivalences are over the base. We use the canonical tensor model
of the target by modules over the induced algebra. -/
def Descent : Prop :=
  letI := GaloisAlgebra.action (B) t
  letI := GaloisAlgebra.tensorAction k (B) t
  ∃ (m : (K).Monoidal) (l : (J).Monoidal),
    letI := m
    letI := l
    (K).IsEquivalence ∧ (K).Linear k ∧ (J).IsEquivalence ∧ (J).Linear k ∧
      ∃ p : (J) ⋙ EquivariantObject.forget G (M) ≅ F ⋙ (K), p.hom.IsMonoidal

variable [Finite G]

theorem descent_of_galois (d : DominantBySubobjects F)
    [IsIso (canonicalMap (B) t)] :
    Descent k b t := by
  let := (DominantBySubobjects.iff_right k b).mp d
  have s := GaloisAlgebra.separable (B) t
  let := perfect_of_separable k b s
  let := GaloisAlgebra.action (B) t
  let := GaloisAlgebra.tensorAction k (B) t
  let := strong b
  let := comparisonMonoidal (B) t
  have : Mono (MonObj.one (X := A)) := by
    let := IsSplitMono.mk' (f := F.map (MonObj.one (X := A)))
      ⟨b.counit.app (𝟙_ D) ≫ Functor.LaxMonoidal.ε F, by
        erw [← assoc,one_counit,Functor.Monoidal.η_ε]⟩
    exact F.mono_of_mono_map inferInstance
  let : (J).IsEquivalence := inferInstanceAs (effective (B) t).functor.IsEquivalence
  have lin : (J).Linear k := by
    constructor
    intro X Y f r
    apply EquivariantObject.Hom.ext
    exact (rightModuleMonad (A)).free.map_smul r f
  refine ⟨inferInstance,inferInstance,modules_equivalence b,modulesLinear k b,
    inferInstance,lin,triangle b,?_⟩
  have w := triangle_monoidal b
  constructor
  · change (𝟙 _ ≫ Functor.LaxMonoidal.ε (rightModuleMonad (A)).free) ≫ _ = _
    rw [id_comp]
    exact w.unit
  · intro X Y
    change (𝟙 _ ≫ Functor.LaxMonoidal.μ (rightModuleMonad (A)).free X Y) ≫ _ = _
    rw [id_comp]
    exact w.tensor X Y

end TensorFunctor
end CatLib
