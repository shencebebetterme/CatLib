/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:16:03 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.StabilizerExtension
public import Mathlib.RepresentationTheory.Irreducible

/-! # The irreducible multiplicity representation of a simple equivariant object

Let `Y` be simple in the equivariantization and `X` a simple constituent
of its carrier. Every nonzero `f : X ⟶ Y.obj` generates the whole multiplicity
representation under the stabilizer extension. Indeed, the induced epimorphism
splits after forgetting equivariance. A map into any nonzero coordinate
of the splitting gives a stabilizer lift by simplicity.

This is the irreducibility direction of Burciu–Natale, *Fusion rules of
equivariantizations of fusion categories*, Corollary 2.13. It works without
semisimplicity of the ambient category or an invertible group order.
-/

@[expose] public section
namespace CatLib.CategoricalGroupAction.StabilizerLift
open CategoryTheory Limits EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [∀ g : G, (act C g).Linear k]
    {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]

/-- For a finite-length carrier, every arrow `t : X ⟶ Y.obj` belongs to any
subrepresentation containing a given nonzero arrow `f : X ⟶ Y.obj`. -/
theorem multiplicity_mem_of_ne_zero (fin : HasFiniteLength Y.obj)
    (S : Subrepresentation (multiplicityRepresentation k X Y)) {f : X ⟶ Y.obj}
    (fm : f ∈ S) (hf : f ≠ 0) (t : X ⟶ Y.obj) : t ∈ S := by
  classical
  let := Fintype.ofFinite G
  have split := (semisimple_obj_and_split (Y := Y) hf fin).2
  let p := (inductionDesc (Y := Y) f).hom
  let i : X ⟶ ⨁ orbit G X := t ≫ section_ p
  have e : t = ∑ g : G, (i ≫ biproduct.π (orbit G X) g) ≫
      biproduct.ι (orbit G X) g ≫ p := by
    simp_rw [Category.assoc, ← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    simp [i]
  rw [e]
  apply S.toSubmodule.sum_mem
  intro g _
  let a := i ≫ biproduct.π (orbit G X) g
  by_cases z : a = 0
  · rw [show i ≫ biproduct.π (orbit G X) g = 0 from z, zero_comp]
    exact S.toSubmodule.zero_mem
  have : Simple (orbit G X g) := simple_obj (act C g) X
  have : IsIso a := isIso_of_hom_simple z
  let b : StabilizerLift G X := ⟨g, (asIso a).symm⟩
  have m := S.apply_mem_toSubmodule b fm
  rw [multiplicityRepresentation_apply] at m
  dsimp only [p, inductionDesc]
  rw [biproduct.ι_desc]
  exact m

/-- The stabilizer extension acts irreducibly on `Hom(X,Y.obj)` if this
space is nonzero, with no assumption on the characteristic of `k`. -/
theorem multiplicityRepresentation_irreducible [LocallyFinite k C] {f : X ⟶ Y.obj}
    (hf : f ≠ 0) : (multiplicityRepresentation k X Y).IsIrreducible := by
  let ρ := multiplicityRepresentation k X Y
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊤, ⊥, fun eq => hf ?_⟩
    have m : f ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
    rw [eq] at m
    exact m
  apply IsSimpleOrder.of_forall_eq_top
  intro S hs
  have ne : S.toSubmodule ≠ ⊥ := fun eq => hs (Subrepresentation.toSubmodule_injective eq)
  obtain ⟨v, m, hv⟩ := S.toSubmodule.ne_bot_iff.mp ne
  exact top_unique fun t _ => multiplicity_mem_of_ne_zero k
    (LocallyFinite.finite_length (k := k) Y.obj) S m hv t

end CatLib.CategoricalGroupAction.StabilizerLift
