/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:33 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Pairing
public import CatLib.TwoCategory.StateSum.Pivotal.Bending

/-! # Surface traces and simple dimensions

Douglas–Reutter, Definitions 2.3.1, 2.3.8, Propositions 2.3.11, 2.3.14.
Bend the strand into a morphism out of the tensor unit, then take its
left planar trace. The nonvanishing of dimensions of simples and the
nondegeneracy of trace pairings already hold for this choice of closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray

section Trace
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)

/-- A nondegenerate trace pairing on a simple strand has nonzero dimension. -/
theorem trace_id_ne_zero [IsAlgClosed k] [FiniteAbelianCategory k C]
    (f : C) [Simple f] (h : t.radical f f = ⊥) : t.tr f (𝟙 f) ≠ 0 := by
  intro z
  apply id_nonzero f
  change 𝟙 f ∈ (⊥ : Submodule k (f ⟶ f))
  rw [← h]
  intro u
  obtain ⟨a,ha⟩ := (split_of_isAlgClosed C k f).2 (End.of u)
  have e : a • 𝟙 f = u := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom ha
  rw [Category.id_comp, ← e, map_smul, z, smul_zero]

/-- Resolving the strand as `∑ p i ≫ j i = 𝟙 f` reduces a closed coupon
to the sum of its diagonal matrix entries. -/
theorem trace_resolution {A : Type*} [Fintype A] {f : C} {s : A → C}
    (p : ∀ i, f ⟶ s i) (j : ∀ i, s i ⟶ f) (e : ∑ i, p i ≫ j i = 𝟙 f) (u : f ⟶ f) :
    t.tr f u = ∑ i, t.tr (s i) (j i ≫ u ≫ p i) := by
  conv_lhs => rw [← Category.id_comp u, ← e, Preadditive.sum_comp, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, t.cyclic, Category.assoc]

end Trace

namespace Planar
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X D Y : B}
  (P : Planar B) (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
  (lin : TensorLinear k G) (d : G.DualPair X D)

/-- The front spherical trace `trL(i_X ◁ (D ⊗ u))` with values in the field. -/
def front (lin : TensorLinear k G) (d : G.DualPair X D) (Y : B) : CyclicTrace k (X ⟶ Y) k := by
  let := lin.left_add D X Y
  let := lin.left_linear D X Y
  let T := P.trace k G.unit (G.obj D Y)
  exact {
    tr f := (T.tr ((bend d Y).obj f)).comp
      ((bend d Y).mapLinearMap k)
    cyclic u v := by
      change T.tr _ ((bend d Y).map (u ≫ v)) = T.tr _ ((bend d Y).map (v ≫ u))
      rw [Functor.map_comp, Functor.map_comp, T.cyclic] }

/-- Nondegeneracy for arbitrary boundary objects. A return coupon for the
bent strand lifts uniquely through the duality equivalence. -/
theorem radical_front (f g : X ⟶ Y) : (P.front k lin d Y).radical f g = ⊥ := by
  let := lin.left_add D X Y
  let := bend_isEquivalence k lin d Y
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  apply (bend d Y).map_injective
  rw [Functor.map_zero]
  change (bend d Y).map u ∈ (⊥ : Submodule k (_ ⟶ _))
  rw [← P.radical k]
  intro w
  obtain ⟨v,rfl⟩ := (bend d Y).map_surjective w
  rw [← Functor.map_comp]
  exact hu v

/-- The dimension of a strand is the trace of its identity coupon. -/
def dimension (f : X ⟶ Y) : k := (P.front k lin d Y).tr f (𝟙 f)

/-- Isomorphic strands have equal dimensions. -/
theorem dimension_iso {f g : X ⟶ Y} (e : f ≅ g) :
    P.dimension k lin d f = P.dimension k lin d g := by
  simpa only [dimension, Iso.hom_inv_id, Iso.inv_hom_id] using
    (P.front k lin d Y).cyclic e.hom e.inv

/-- A simple strand has nonzero dimension, even with nonsimple boundaries. -/
theorem dimension_ne_zero (f : X ⟶ Y) [Simple f] : P.dimension k lin d f ≠ 0 := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  exact trace_id_ne_zero _ f (P.radical_front k lin d f f)

/-- The sphere coloured by a simple object evaluates to a nonzero scalar. -/
theorem sphere_ne_zero [SimpleObject X] : P.dimension k lin d (𝟙 X) ≠ 0 :=
  P.dimension_ne_zero k lin d (𝟙 X)

end Planar
end CatLib.TwoCategory.StateSum
