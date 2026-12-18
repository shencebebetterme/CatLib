/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:28:50 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.FusionCategory.Grading.DisjointAdjoint

/-! # Full faithfulness of free induction on a disjoint subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open ClosedSimpleClasses
universe u
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type u} [Field k] [IsAlgClosed k] {C D : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  [Fintype (SimpleClass D)]
  (j : LinearBraidedEmbedding k C D) (T : ClosedSimpleClasses k D)
  (d : ∀ i, T.mem i → (FusionImage.classes k j.F j.ff).mem i → i = fusionUnitClass k)
  (A : D) [MonObj A] (ha : T.property A) (conn : Module.finrank k (𝟙_ D ⟶ A) = 1)

include d ha conn in
omit [MonObj A] in
theorem disjoint_finrank (X Y : C) :
    Module.finrank k (j.F.obj X ⟶ j.F.obj Y ⊗ A) = Module.finrank k (X ⟶ Y) := by
  let S := FusionImage.classes k j.F j.ff
  have hx (V : C) : S.property (j.F.obj V) :=
    (FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage V)
  let := FusionCategory.simpleUnit (C := D) k
  let e := LinearEquiv.ofBijective (j.F.mapLinearMap k) (j.ff.map_bijective X Y)
  rw [(Linear.homCongr k (λ_ (j.F.obj X)).symm (β_ (j.F.obj Y) A)).finrank_eq,
    tensorProduct_hom_finrank d T.isTensor.unit (hx X) ha (hx Y),
    ← simple_hom_finrank_swap k (𝟙_ D) A,e.finrank_eq,conn,one_mul]

/-- Induction can only enlarge the Hom spaces via nontrivial
constituents common to the subcategory and the algebra. -/
def disjoint_free : (j.F ⋙ (rightModuleMonad A).free).FullyFaithful := by
  let M := rightModuleMonad A
  let e (X Y : C) := M.adj.homEquiv (j.F.obj X) (M.free.obj (j.F.obj Y))
  let i (X Y : C) := Equiv.ofBijective (freeOnGenerator k j.F A X Y)
    (freeOnGenerator_bijective_of_finrank k j.F A j.ff X Y conn
      (disjoint_finrank j T d A ha conn X Y))
  have fac {X Y : C} (f : X ⟶ Y) :
      e X Y (M.free.map (j.F.map f)) = i X Y f := by
    simp only [e, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
    exact (M.η.naturality (j.F.map f)).symm
  exact {
    preimage := fun {X Y} f => (i X Y).symm (e X Y f)
    map_preimage := fun {X Y} f => (e X Y).injective ((fac _).trans ((i X Y).apply_symm_apply _))
    preimage_map := fun {X Y} f => by
      change (i X Y).symm (e X Y (M.free.map (j.F.map f))) = f
      rw [fac,Equiv.symm_apply_apply] }

end CatLib.LocalModules
