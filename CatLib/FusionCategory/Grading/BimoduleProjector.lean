/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:30:55 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.SubcategoryProjector
public import Mathlib.CategoryTheory.Monoidal.Bimod

/-! # Homogeneous projections of bimodule objects

When the two acting algebras lie in the neutral component, projecting
the underlying object onto any degree respects both module actions.
Consequently the carrier of a simple bimodule has a unique degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading

open CategoryTheory Limits MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
    (γ : FusionGrading k C G)

/-- The natural projection onto the summands of degree `g`. -/
abbrev degreeProjector (g : G) : 𝟭 C ⟶ 𝟭 C :=
  simpleSupportProjector k (fun i => γ.degree i = g)

/-- A homogeneous object is fixed by the projection to its own degree
and annihilated by the other degree projections. -/
theorem degreeProjector_of_component {X : C} {d : G} (hX : γ.component k C d X) (g : G) :
    (γ.degreeProjector g).app X = if d = g then 𝟙 X else 0 := by
  apply hom_ext_from_simple k
  intro i f
  by_cases nz : f = 0
  · simp [nz]
  refine (comp_simpleSupportProjector (k := k) (X := X) (fun i => γ.degree i = g) i f).trans ?_
  rw [hX i ⟨f,nz⟩]
  split <;> simp

/-- An additive functor preserving the degree of every simple summand
commutes with the projections onto the homogeneous components. -/
theorem degreeProjector_map (F : C ⥤ C) [F.Additive]
    (pres : ∀ i : SimpleClass C, γ.component k C (γ.degree i) (F.obj i.rep))
    (g : G) (X : C) :
    (γ.degreeProjector g).app (F.obj X) = F.map ((γ.degreeProjector g).app X) := by
  apply map_ext_simple k F
  intro i f
  have onRep : (γ.degreeProjector g).app (F.obj i.rep) =
      F.map ((γ.degreeProjector g).app i.rep) := by
    rw [γ.degreeProjector_of_component (pres i), simpleSupportProjector_rep]
    split <;> simp
  rw [show F.map f ≫ (γ.degreeProjector g).app (F.obj X) =
    (γ.degreeProjector g).app (F.obj i.rep) ≫ F.map f from
      (γ.degreeProjector g).naturality (F.map f), onRep, ← F.map_comp, ← F.map_comp]
  exact congrArg F.map ((γ.degreeProjector g).naturality f).symm

variable {A B : Mon C} (hA : γ.component k C 1 A.X) (hB : γ.component k C 1 B.X)

/-- Projection onto a single carrier degree is natural in bimodules over
any two neutral associative algebras. -/
def bimodDegreeProjector (g : G) : 𝟭 (Bimod A B) ⟶ 𝟭 (Bimod A B) where
  app M := {
    hom := (γ.degreeProjector g).app M.X
    left_act_hom := by
      have pres (i : SimpleClass C) : γ.component k C (γ.degree i) (A.X ⊗ i.rep) := by
        simpa using γ.tensor_support hA ((γ.component_simple_rep _ i).mpr rfl)
      exact ((γ.degreeProjector g).naturality M.actLeft).trans
        (congrArg (· ≫ M.actLeft) (γ.degreeProjector_map (tensorLeft A.X) pres g M.X))
    right_act_hom := by
      have pres (i : SimpleClass C) : γ.component k C (γ.degree i) (i.rep ⊗ B.X) := by
        simpa using γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl) hB
      exact ((γ.degreeProjector g).naturality M.actRight).trans
        (congrArg (· ≫ M.actRight) (γ.degreeProjector_map (tensorRight B.X) pres g M.X)) }
  naturality _ _ f := Bimod.hom_ext _ _ ((γ.degreeProjector g).naturality f.hom)

@[simp] theorem bimodDegreeProjector_hom (g : G) (M : Bimod A B) :
    ((γ.bimodDegreeProjector hA hB g).app M).hom = (γ.degreeProjector g).app M.X := rfl

theorem bimodDegreeProjector_idempotent (g : G) :
    γ.bimodDegreeProjector hA hB g ≫ γ.bimodDegreeProjector hA hB g =
      γ.bimodDegreeProjector hA hB g := by
  ext M : 2
  apply Bimod.hom_ext
  exact NatTrans.congr_app (simpleSupportProjector_idempotent (k := k) (fun i => γ.degree i = g)) M.X


omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The categorical zero morphism has zero underlying arrow for any choice of
zero morphisms on the bimodule category. -/
theorem bimod_zero_hom [HasZeroMorphisms (Bimod A B)] (M N : Bimod A B) :
    (0 : M ⟶ N).hom = 0 := by
  let z : N ⟶ N := ⟨0, by simp, by simp⟩
  have eq := congrArg Bimod.Hom.hom (show (0 : M ⟶ N) ≫ z = 0 from zero_comp)
  change (0 : M ⟶ N).hom ≫ (0 : N.X ⟶ N.X) = (0 : M ⟶ N).hom at eq
  simpa using eq.symm

include hA hB in
/-- A simple bimodule over neutral algebras has a unique homogeneous carrier
degree. No separability or commutativity of the algebras is required. -/
theorem existsUnique_component_of_simple_bimod [Preadditive (Bimod A B)] [HasKernels (Bimod A B)]
    (M : Bimod A B) [Simple M] : ∃! g : G, γ.component k C g M.X := by
  classical
  obtain ⟨i, f, hf⟩ : ∃ (i : SimpleClass C) (f : i.rep ⟶ M.X), f ≠ 0 := by
    by_contra! h
    apply id_nonzero M
    apply Bimod.hom_ext
    rw [Bimod.id_hom', bimod_zero_hom]
    exact hom_ext_from_simple k (fun i f => by simp [h i f])
  let g := γ.degree i
  let p : M ⟶ M := (γ.bimodDegreeProjector hA hB g).app M
  have fixed : f ≫ p.hom = f := by
    simpa [p, g] using comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) i f
  have nz : p ≠ 0 := by
    intro eq
    exact hf (by simpa [eq, bimod_zero_hom] using fixed.symm)
  let := isIso_of_hom_simple nz
  have idemp : p ≫ p = p := NatTrans.congr_app (γ.bimodDegreeProjector_idempotent hA hB g) M
  have one : p = 𝟙 M := (cancel_epi p).mp (by simpa only [Category.comp_id] using idemp)
  have oneX : (γ.degreeProjector g).app M.X = 𝟙 M.X := congrArg Bimod.Hom.hom one
  refine ⟨g, ?_, fun d hd => (hd i ⟨f, hf⟩).symm⟩
  intro j occ
  obtain ⟨v, hv⟩ := occ
  by_contra hn
  have z := comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) j v
  change v ≫ (γ.degreeProjector g).app M.X = _ at z
  exact hv (by simpa [oneX, hn] using z)

end CatLib.FusionGrading
