/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:04:26 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Circular
public import CatLib.TwoCategory.StateSum.Pivotal.RightBending

/-! # Nondegeneracy of the two surface traces

In Douglas–Reutter, Remark 2.2.12, the two orientations yield
nondegenerate pairings even when the tensor unit is not simple.
We keep their values in the endomorphisms of the identity on the
unit. Bending in either direction reduces the claim to the planar
pairing. Neither circularity nor sphericality is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Limits Bicategory Gray
set_option backward.isDefEq.respectTransparency false

section Pairing
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A nonzero arrow has a nonzero pairing in the endomorphisms of its
target. Project to a simple summand where the arrow is nonzero, then
split the resulting epimorphism. -/
private theorem exists_return_comp {C : Type*} [Category* C] [Abelian C] {A D : C}
    (hA : IsFiniteSemisimple A) (hD : IsFiniteSemisimple D)
    (p : A ⟶ D) (hp : p ≠ 0) : ∃ q : D ⟶ A, q ≫ p ≠ 0 := by
  obtain ⟨n,V,hV,⟨e⟩⟩ := hD
  have h : ∃ i, p ≫ e.hom ≫ biproduct.π V i ≠ 0 := by
    by_contra! z
    apply hp
    apply (cancel_mono e.hom).mp
    exact biproduct.hom_ext _ _ fun i => by simpa using z i
  obtain ⟨i,hi⟩ := h
  let := hV i
  let r := e.hom ≫ biproduct.π V i
  let := epi_of_nonzero_to_simple hi
  let := hA.isSplitEpi (p ≫ r)
  refine ⟨r ≫ section_ (p ≫ r), fun eq => hi ?_⟩
  have w := congrArg (fun t : D ⟶ D => t ≫ r) eq
  simp only [Category.assoc, IsSplitEpi.id, Category.comp_id, zero_comp] at w
  change p ≫ r = 0
  rw [w, comp_zero]

variable {B : Type*} [Bicategory B] {X Y : B} (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B]

/-- The endomorphism-valued planar pairing has zero radical for an arbitrary source. -/
theorem Planar.leftTrace_radical (P : Planar B) (f g : X ⟶ Y) :
    (P.leftTrace k X Y).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  let a := P.dual g
  apply (a.capEquiv f).injective
  rw [Ambi.capEquiv_apply a (0 : f ⟶ g), show (0 : f ⟶ g) ▷ a.star = 0 from
    (postcomp X a.star).map_zero _ _, zero_comp]
  by_contra nz
  obtain ⟨q,hq⟩ := exists_return_comp (LocallyFiniteSemisimple.semisimple (k := k) _)
    (LocallyFiniteSemisimple.semisimple (k := k) _) _ nz
  apply hq
  obtain ⟨v,rfl⟩ := (a.cupEquiv f).surjective q
  rw [a.sew]
  exact (P.cyclic_left v u).trans (hu v)

end Pairing

/-- A fully faithful linear functor pulls a nondegenerate trace pairing
on its image back to a nondegenerate pairing on the source. -/
theorem pullTrace_radical {k C D : Type*} [Field k] [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {V : Type*} [AddCommGroup V] [Module k V]
    (t : CyclicTrace k D V) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (f g : C) (h : t.radical (F.obj f) (F.obj g) = ⊥) :
    (pullTrace t F).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  apply F.map_injective
  rw [Functor.map_zero]
  change F.map u ∈ (⊥ : Submodule k (_ ⟶ _))
  rw [← h]
  intro w
  obtain ⟨v,rfl⟩ := F.map_surjective w
  rw [← Functor.map_comp]
  exact hu v

namespace Surface

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    (S : Surface G) (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] (lin : TensorLinear k G)

/-- Endomorphism-valued front trace for an arbitrary tensor unit. -/
def frontLinear (X Y : B) : CyclicTrace k (X ⟶ Y) (𝟙 G.unit ⟶ 𝟙 G.unit) := by
  let := lin.left_add
  let := lin.left_linear
  exact pullTrace (S.planar.leftTrace k G.unit (G.obj (S.dual X) Y))
    (bend (S.positive X) Y)

/-- Endomorphism-valued back trace for an arbitrary tensor unit. -/
def backLinear (X Y : B) : CyclicTrace k (X ⟶ Y) (𝟙 G.unit ⟶ 𝟙 G.unit) := by
  let := lin.right_add
  let := lin.right_linear
  exact pullTrace (S.planar.leftTrace k G.unit (G.obj Y (S.dual X)))
    (rightBend (S.negative X) Y)

theorem frontLinear_apply {f : X ⟶ Y} (u : f ⟶ f) :
    (S.frontLinear k lin X Y).tr f u = S.front u := rfl

theorem backLinear_apply {f : X ⟶ Y} (u : f ⟶ f) :
    (S.backLinear k lin X Y).tr f u = S.back u := rfl

variable [IsAlgClosed k]

/-- Left bending proves nondegeneracy of the front trace. -/
theorem frontLinear_radical (f g : X ⟶ Y) : (S.frontLinear k lin X Y).radical f g = ⊥ := by
  let := lin.left_add
  let := lin.left_linear
  let := bend_isEquivalence k lin (S.positive X) Y
  exact pullTrace_radical (S.planar.leftTrace k G.unit (G.obj (S.dual X) Y))
    (bend (S.positive X) Y) f g (S.planar.leftTrace_radical k _ _)

/-- Right bending proves nondegeneracy of the back trace. -/
theorem backLinear_radical (f g : X ⟶ Y) : (S.backLinear k lin X Y).radical f g = ⊥ := by
  let := lin.right_add
  let := lin.right_linear
  let := rightBend_isEquivalence k lin (S.negative X) Y
  exact pullTrace_radical (S.planar.leftTrace k G.unit (G.obj Y (S.dual X)))
    (rightBend (S.negative X) Y) f g (S.planar.leftTrace_radical k _ _)

variable [SimpleObject G.unit]

/-- Passing to scalars preserves nondegeneracy for a simple tensor unit. -/
theorem back_radical (f g : X ⟶ Y) : (S.backTrace k lin X Y).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  rw [← S.backLinear_radical k lin f g]
  intro v
  exact (scalar k G.unit).injective ((hu v).trans (map_zero (scalar k G.unit)).symm)

/-- In particular, the back evaluation of a simple identity coupon is nonzero. -/
theorem backTrace_id_ne_zero (f : X ⟶ Y) [Simple f] :
    (S.backTrace k lin X Y).tr f (𝟙 f) ≠ 0 := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  exact trace_id_ne_zero _ f (S.back_radical k lin f f)

end Surface
end CatLib.TwoCategory.StateSum
