/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:15:12 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableComparison
public import CatLib.TensorCategory.Equivariantization.OrbitCoproduct
public import CatLib.TensorCategory.Deequivariantization.Translation
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Separable equivariantization over additive categories

Averaging requires only unique division of every morphism by the
order of the group. The action may have nontrivial coherence isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false

section
variable (G C : Type*) [Group G] [Fintype G] [Category* C] [CategoricalGroupAction G C]
  [Preadditive C] [∀ g : G, (act C g).Additive]
  (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

/-- Average an underlying morphism and recover the numerator by
multiplying it by the group order. -/
def average (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) : X ⟶ Y where
  hom := (div X.obj Y.obj).surjective (∑ g : G, translate g X Y f) |>.choose
  comm g := by
    apply (invariant_iff g X Y _).mp
    apply (div X.obj Y.obj).injective
    have eq := ((div X.obj Y.obj).surjective (∑ g : G, translate g X Y f)).choose_spec
    dsimp only at eq ⊢
    rw [translate,← Preadditive.comp_nsmul,← Preadditive.nsmul_comp,
      ← Functor.map_nsmul,eq,Functor.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
    change ∑ j, translate g X Y (translate j X Y f) = _
    simpa only [Equiv.coe_mulLeft,← translate_mul] using
      (Equiv.sum_comp (Equiv.mulLeft g) fun l => translate l X Y f)

theorem average_order (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) :
    Fintype.card G • (average G C div X Y f).hom = ∑ g : G, translate g X Y f :=
  ((div X.obj Y.obj).surjective _).choose_spec

/-- Chen, Lemma 4.4(1), in the preadditive setting. -/
def forgetSeparation : FunctorSeparation (forget G C) where
  lift {X Y} f := average G C div X Y f
  retract {X Y} f := by
    apply Hom.ext
    apply (div X.obj Y.obj).injective
    change Fintype.card G • (average G C div X Y f.hom).hom = _
    rw [average_order]
    simp
  pre {X Y Z} f g := by
    apply Hom.ext
    apply (div X.obj Z.obj).injective
    dsimp only [forget_map, comp_hom]
    rw [average_order,← Preadditive.comp_nsmul,average_order,Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun l _ => (translate_comp l X Y Z f.hom g).trans
      (by rw [translate_hom])
  post {X Y Z} f g := by
    apply Hom.ext
    apply (div X.obj Z.obj).injective
    dsimp only [forget_map, comp_hom]
    rw [average_order,← Preadditive.nsmul_comp,average_order,Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun l _ => (translate_comp l X Y Z f g.hom).trans
      (by rw [translate_hom])

/-- Chen, Lemma 4.4(2), for any choice of induction left adjoint. -/
def orbitSeparation {L : C ⥤ EquivariantObject G C} (adj : L ⊣ forget G C) :
    MonadSeparation adj.toMonad :=
  (forgetSeparation G C div).monad adj

end

section
variable (H D : Type*) [Group H] [Fintype H] [Category* D] [CategoricalGroupAction H D]
    [Preadditive D] [HasFiniteBiproducts D]

/-- Lemma 4.4(1)–(2) starting with an additive category and unique
division by the group order, without supplying any adjunction. -/
theorem separable_orbit
    (div : ∀ X Y : D, Function.Bijective (fun f : X ⟶ Y => Fintype.card H • f)) :
    Nonempty (FunctorSeparation (forget H D)) ∧
    Nonempty (MonadSeparation (OrbitCoproduct.adjunction H D).toMonad) := by
  let (g : H) : (act D g).Additive := (act D g).additive_of_preserves_binary_products
  exact ⟨⟨forgetSeparation H D div⟩,⟨orbitSeparation H D div (OrbitCoproduct.adjunction H D)⟩⟩

end
end CatLib.EquivariantObject
