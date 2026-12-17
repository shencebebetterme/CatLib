/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:03:42 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExtendSimpleDesc

/-! # Extending a prescribed component at a simple object (EGNO 7.13.11)

An exact functor with projective values on the simples admits a presentation
by their projective covers. For a right exact target functor, a prescribed
component at a simple can be lifted along its cover. The other simple
classes may be assigned zero. No splitting of the source category into a
direct sum of simple objects is used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*}
    [Category* C] [Abelian C] [Linear k C]
    [Category* D] [Abelian D] [Linear k D]

namespace SimpleProjectiveCovers

variable [LocallyFinite k C] (P : SimpleProjectiveCovers C) (split : IsSplit k C)
    (F G : C ⥤ D) [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Linear k]

include split in
/-- Given sections `jᵢ` of the images of the cover maps, a transformation out
of `F` amounts to assigning maps `F(Sᵢ) ⟶ G(Pᵢ)` along these sections. -/
theorem existsUnique_natTrans [F.Additive] [G.Additive]
    (j : ∀ i : SimpleClass C, F.obj i.rep ⟶ F.obj (P.obj i))
    (hj : ∀ i, j i ≫ F.map (P.π i) = 𝟙 _)
    (h : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj (P.obj i)) :
    ∃! α : F ⟶ G, ∀ i, j i ≫ α.app (P.obj i) = h i := by
  let b (X : C) (i : SimpleClass C) : (P.obj i ⟶ X) →ₗ[k] (F.obj i.rep ⟶ G.obj X) :=
    (Linear.leftComp k (G.obj X) (h i)).comp (G.mapLinearMap k)
  choose t ht using fun X => (P.existsUnique_desc k split F j hj (b X)).exists
  have components (X : C) (i : SimpleClass C) (f : P.obj i ⟶ X) :
      j i ≫ F.map f ≫ t X = h i ≫ G.map f := ht X i f
  have nat {X Y : C} (f : X ⟶ Y) : F.map f ≫ t Y = t X ≫ G.map f := by
    let b' (i : SimpleClass C) := (b Y i).comp (Linear.rightComp k (P.obj i) f)
    apply (P.existsUnique_desc k split F j hj b').unique
    · intro i g
      rw [← Category.assoc (F.map g), ← F.map_comp, components]
      rfl
    · intro i g
      change j i ≫ F.map g ≫ t X ≫ G.map f = h i ≫ G.map (g ≫ f)
      rw [← Category.assoc (F.map g), ← Category.assoc, components, Category.assoc, G.map_comp]
  let α : F ⟶ G := ⟨t, @nat⟩
  refine ⟨α, fun i => ?_, fun β hβ => NatTrans.ext (funext fun X => ?_)⟩
  · change j i ≫ t (P.obj i) = _
    simpa using components _ i (𝟙 _)
  · apply (P.existsUnique_desc k split F j hj (b X)).unique _ (ht X)
    intro i f
    rw [β.naturality, ← Category.assoc, hβ]
    rfl

include P split in
/-- A linear map at one simple object extends whenever its image in the
source functor is projective, as are the images of the other simples. -/
theorem exists_natTrans_of_simple [PreservesFiniteColimits G]
    (proj : ∀ (X : C) [Simple X], Projective (F.obj X))
    (S : C) [Simple S] (p : F.obj S ⟶ G.obj S) :
    ∃ α : F ⟶ G, α.app S = p := by
  classical
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F
    (inferInstanceAs (PreservesFiniteColimits F))
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ G
    (inferInstanceAs (PreservesFiniteColimits G))
  let (i : SimpleClass C) : Projective (F.obj i.rep) := proj i.rep
  let (i : SimpleClass C) : Epi (P.π i) := (P.isCover i).epi
  let j (i : SimpleClass C) := Projective.factorThru (𝟙 (F.obj i.rep)) (F.map (P.π i))
  have hj (i : SimpleClass C) : j i ≫ F.map (P.π i) = 𝟙 _ :=
    Projective.factorThru_comp _ _
  let i := SimpleClass.of S
  let e : i.rep ≅ S := SimpleClass.repOfIso S
  let q := P.π i ≫ e.hom
  obtain ⟨u, hu⟩ := Projective.factors (F.map e.hom ≫ p) (G.map q)
  let h : ∀ l : SimpleClass C, F.obj l.rep ⟶ G.obj (P.obj l) :=
    Function.update (fun _ => 0) i u
  have hi : h i = u := Function.update_self _ _ _
  obtain ⟨α, hα, _⟩ := P.existsUnique_natTrans k split F G j hj h
  refine ⟨α, (cancel_epi (F.map e.hom)).mp ?_⟩
  have eq : j i ≫ F.map q = F.map e.hom := by
    rw [show q = P.π i ≫ e.hom from rfl, F.map_comp, ← Category.assoc, hj, Category.id_comp]
  calc
    F.map e.hom ≫ α.app S = (j i ≫ F.map q) ≫ α.app S := by rw [eq]
    _ = F.map e.hom ≫ p := by rw [Category.assoc, α.naturality, ← Category.assoc, hα, hi, hu]

end SimpleProjectiveCovers

/-- Over an algebraically closed field every component at a simple object
extends from an exact projective-valued functor to a right exact functor.
The target abelian category need not be finite. -/
theorem exists_natTrans_of_simple [IsAlgClosed k] [FiniteAbelianCategory k C]
    (F G : C ⥤ D) [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Linear k] [PreservesFiniteColimits G] (proj : ∀ X, Projective (F.obj X))
    (S : C) [Simple S] (p : F.obj S ⟶ G.obj S) :
    ∃ α : F ⟶ G, α.app S = p :=
  (SimpleProjectiveCovers.choose k C).exists_natTrans_of_simple k (split_of_isAlgClosed C k)
    F G (fun X _ => proj X) S p

end CatLib
