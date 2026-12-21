/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:28:37 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Resolution

/-! # Linear extension from an arbitrary family of direct sum generators -/
@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {ι M D : Type*} [Category* M] [Preadditive M] [Category* D] [Preadditive D]
    {J : ι → M} {X Y Z : M}

variable {k : Type*} [Field k] [Linear k M] [Linear k D]

structure Data (k : Type*) [Field k] [Linear k M] [Linear k D] (J : ι → M) (V : ι → D) where
  map : ∀ i j, (J i ⟶ J j) →ₗ[k] (V i ⟶ V j)
  id : ∀ i, map i i (𝟙 _) = 𝟙 _
  comp : ∀ i j l (f : J i ⟶ J j) (g : J j ⟶ J l),
    map i l (f ≫ g) = map i j f ≫ map j l g

namespace Data
variable {V : ι → D} (A : Data k J V) (h : Generates J) [HasFiniteBiproducts D]

def piece (X : M) := (h X).some

def family (X : M) (i : Fin (piece h X).n) := V ((piece h X).idx i)

def entry (f : X ⟶ Y) (i : Fin (piece h X).n) (j : Fin (piece h Y).n) :
    family (V := V) h X i ⟶ family (V := V) h Y j :=
  A.map _ _ ((piece h X).j i ≫ f ≫ (piece h Y).p j)

omit [HasFiniteBiproducts D] in
theorem through (a b : ι) (u : J a ⟶ X) (v : X ⟶ J b) :
    ∑ i, A.map _ _ (u ≫ (piece h X).p i) ≫ A.map _ _ ((piece h X).j i ≫ v) =
      A.map _ _ (u ≫ v) := by
  simp only [← A.comp,assoc,← map_sum,← Preadditive.comp_sum]
  simp only [← assoc (Resolution.p _ _),← Preadditive.sum_comp,Resolution.total,id_comp]

def extension : M ⥤ D where
  obj X := ⨁ family (V := V) h X
  map f := biproduct.matrix (A.entry h f)
  map_id X := by
    ext j i
    by_cases e : i = j
    · subst j
      simp [entry,A.id,Resolution.retract,family]
    · simp [entry,e,(piece h X).orth i j e]
  map_comp {X Y Z} f g := by
    ext j i
    rw [biproduct.ι_matrix_assoc,biproduct.lift_π,assoc (biproduct.matrix _),biproduct.ι_matrix_assoc,
      biproduct.matrix_π,biproduct.lift_desc]
    simpa only [entry,assoc] using
      (A.through h _ _ ((piece h X).j i ≫ f) (g ≫ (piece h Z).p j)).symm

instance : (A.extension h).Additive where
  map_add := by
    intro X Y f g
    dsimp only [extension]
    ext j i
    simp [entry,Preadditive.comp_add,Preadditive.add_comp]

instance : (A.extension h).Linear k where
  map_smul := by
    intro X Y f r
    dsimp only [extension]
    ext j i
    simp [entry,Linear.comp_smul,Linear.smul_comp]

end Data
end CatLib.SumGenerators
