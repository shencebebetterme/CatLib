/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:52:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterRestriction

/-! # The full center as a left center of an induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

/-- A subalgebra is the left center when it represents maps commuting
with multiplication via the positive crossing. -/
structure IsLeftCenter {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    {V L : B} [MonObj V] [MonObj L] (i : L ⟶ V) : Prop where
  algebra : IsMonHom i
  mono : Mono i
  central : i ▷ V ≫ μ[V] = (β_ L V).hom ≫ V ◁ i ≫ μ[V]
  universal {X : B} (q : X ⟶ V)
    (h : q ▷ V ≫ μ[V] = (β_ X V).hom ≫ V ◁ q ≫ μ[V]) : ∃ p : X ⟶ L, p ≫ i = q

theorem IsLeftCenter.unique {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    {V L T : B} [MonObj V] [MonObj L] [MonObj T] {i : L ⟶ V} {j : T ⟶ V}
    (a : IsLeftCenter i) (b : IsLeftCenter j) : Nonempty (Mon.mk L ≅ Mon.mk T) := by
  obtain ⟨p,hp⟩ := b.universal i a.central
  obtain ⟨q,hq⟩ := a.universal j b.central
  let := a.mono
  let := b.mono
  let := a.algebra
  let := b.algebra
  let e : L ≅ T := ⟨p,q,
    (cancel_mono i).mp (by rw [Category.assoc,hq,hp,Category.id_comp]),
    (cancel_mono j).mp (by rw [Category.assoc,hp,hq,Category.id_comp])⟩
  have h : IsMonHom p := {
    one_hom := (cancel_mono j).mp (by rw [Category.assoc,hp,IsMonHom.one_hom,IsMonHom.one_hom])
    mul_hom := (cancel_mono j).mp (by
      rw [Category.assoc,hp,IsMonHom.mul_hom,Category.assoc,IsMonHom.mul_hom j,
        tensorHom_comp_tensorHom_assoc,hp]) }
  let : IsMonHom e.hom := h
  exact ⟨Mon.mkIso' e⟩

namespace FullCenter
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    {V : Center C} [MonObj V] (u : V.1 ⟶ A)
    (one : η[V].f ≫ u = η[A])
    (mul : μ[V].f ≫ u = (u ⊗ₘ u) ≫ μ[A])
    (bij : ∀ X : Center C, Function.Bijective (fun f : X ⟶ V => f.f ≫ u))
    (epi : ∀ X : C, Epi (X ◁ u))

include mul bij epi in
theorem left_iff {X : Center C} (q : X ⟶ V) :
    q ▷ V ≫ μ[V] = (β_ X V).hom ≫ V ◁ q ≫ μ[V] ↔ IsCentralMap A X (q.f ≫ u) := by
  rw [← (bij (X ⊗ V)).injective.eq_iff]
  change (q.f ▷ V.1 ≫ μ[V].f) ≫ u =
    ((X.2.β V.1).hom ≫ V.1 ◁ q.f ≫ μ[V].f) ≫ u ↔ _
  let := epi X.1
  unfold IsCentralMap
  rw [← cancel_epi (X.1 ◁ u)]
  simp only [Category.assoc,mul,whiskerRight_comp_tensorHom_assoc,
    whiskerLeft_comp_tensorHom_assoc]
  rw [HalfBraiding.naturality_assoc,← Category.assoc (X.1 ◁ u),
    ← MonoidalCategory.tensorHom_def',← Category.assoc (u ▷ X.1),
    ← MonoidalCategory.tensorHom_def]

include one mul bij epi in
/-- This applies to any algebra representing the right adjoint to
the forgetful functor at A, with epic multiplicative counit. -/
theorem isLeftCenter (P : FullCenter A) :
    ∃ i : P.obj ⟶ V, IsLeftCenter i ∧ i.f ≫ u = P.map := by
  obtain ⟨i,h⟩ := (bij P.obj).surjective P.map
  change i.f ≫ u = P.map at h
  refine ⟨i,⟨⟨?_,?_⟩,⟨?_⟩,?_,?_⟩,h⟩
  · apply (bij _).injective
    change (η[P.obj].f ≫ i.f) ≫ u = η[V].f ≫ u
    rw [Category.assoc,h,one]
    exact P.fac ..
  · apply (bij _).injective
    change (μ[P.obj].f ≫ i.f) ≫ u = ((i.f ⊗ₘ i.f) ≫ μ[V].f) ≫ u
    rw [Category.assoc,h,Category.assoc,mul,tensorHom_comp_tensorHom_assoc,h]
    exact P.fac ..
  · intro X f g e
    apply P.hom_ext
    rw [← h,← Category.assoc,← Category.assoc,show f.f ≫ i.f = g.f ≫ i.f from congrArg Center.Hom.f e]
  · rw [left_iff u mul bij epi,h]
    exact P.central
  · intro X q t
    let p := P.lift _ ((left_iff u mul bij epi q).mp t)
    refine ⟨p,(bij X).injective ?_⟩
    change (p.f ≫ i.f) ≫ u = _
    rw [Category.assoc,h]
    exact P.fac ..

end FullCenter
end CatLib
