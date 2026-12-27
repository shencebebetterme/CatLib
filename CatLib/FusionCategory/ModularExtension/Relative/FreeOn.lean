/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.Generator
public import CatLib.TensorCategory.LocalModule.Map
public import CatLib.FusionCategory.ModularExtension.Relative.Transformation

@[expose] public section
/-!
# Functors of free modules

Let `A` be a commutative algebra in a braided category `P`.  A monoidal functor `G : D ⥤ LocalModules A`
is the functor of the free modules on the values of `t : D ⥤ P` when there is a monoidal
transformation from `t` to the underlying objects of `G` whose values are free generators.

* `CatLib.FusionCategory.RelativeProduct.IsFreeOn t A G`: the relation.
* `CatLib.FusionCategory.RelativeProduct.IsFreeOn.exists_iso`: `t` determines `G` up to isomorphism.
* `CatLib.FusionCategory.RelativeProduct.IsFreeOn.map`, `.restrictScalars`, `.stage`, `.tensor`: braided
  functors, isomorphisms of algebras, condensation in stages and tensor products.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits MonObj CatLib.TensorCategory CatLib.LocalModules

namespace CatLib.FusionCategory.RelativeProduct
set_option backward.isDefEq.respectTransparency false

section Lift

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {B : P} [MonObj B] [IsCommMonObj B]
  {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {G : E ⥤ LocalModules B}

/-- The lax monoidal structure of the underlying object of a functor to local modules is the one
that is given by the monoidal structure of the functor. -/
theorem isMonoidal_of_isLaxLift [S : (G ⋙ forget B).LaxMonoidal] (h : IsLaxLift G)
    {t : E ⥤ P} [t.LaxMonoidal] (w : t ⟶ G ⋙ forget B)
    (hw : @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ w _ S) :
    letI := h.coreMonoidal.toMonoidal
    @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ w _ (Functor.LaxMonoidal.comp G (forget B)) := by
  let _ := h.coreMonoidal.toMonoidal
  refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ w _ (Functor.LaxMonoidal.comp G (forget B)) ?_
    fun X Y => ?_
  · rw [Functor.LaxMonoidal.comp_ε G (forget B), forget_ε]
    exact hw.unit.trans (one_unitHom G).symm
  · rw [Functor.LaxMonoidal.comp_μ G (forget B), forget_tensorator]
    exact (hw.tensor X Y).trans (congrArg (_ ≫ ·) (h.tensorπ_tensorIso X Y).symm)

end Lift

section Hom

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {A : P} [MonObj A]
  [IsCommMonObj A]

/-- A morphism from a free generator of a module extends to the module. -/
theorem exists_comp_eq_of_isIso {X : P} {M : LocalModules A} {x : X ⟶ M.obj.A}
    (h : IsIso (x ▷ A ≫ M.obj.a)) (N : LocalModules A) (y : X ⟶ N.obj.A) :
    ∃ f : M ⟶ N, x ≫ f.hom.f = y := by
  have := isIso_freeDesc h
  refine ⟨inv (freeDesc (centralize_of_isIso h) M x) ≫ freeDesc (centralize_of_isIso h) N y, ?_⟩
  have h1 : x = freeGen _ (centralize_of_isIso h) ≫ (freeDesc (centralize_of_isIso h) M x).hom.f :=
    (freeGen_freeDesc _ _ _).symm
  conv_lhs => enter [1]; rw [h1]
  rw [Category.assoc, ← comp_val, IsIso.hom_inv_id_assoc, freeGen_freeDesc]

end Hom

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- The functor `G` to the local modules over `A` is the functor of the free modules on the values
of `t`: a monoidal transformation from `t` to the underlying objects of `G` generates them
freely. -/
def IsFreeOn (t : D ⥤ P) [t.LaxMonoidal] (A : P) [MonObj A] [IsCommMonObj A] (G : D ⥤ LocalModules A)
    [G.LaxMonoidal] : Prop :=
  ∃ u : t ⟶ G ⋙ forget A, NatTrans.IsMonoidal u ∧ ∀ d, IsIso (u.app d ▷ A ≫ (G.obj d).obj.a)

namespace IsFreeOn

variable {A : P} [MonObj A] [IsCommMonObj A] {t t' : D ⥤ P} [t.LaxMonoidal] [t'.LaxMonoidal]
  {G G' : D ⥤ LocalModules A} [G.LaxMonoidal] [G'.LaxMonoidal]

/-- The free modules on isomorphic functors. -/
theorem of_iso_left (h : IsFreeOn t A G) (g : t' ≅ t) [NatTrans.IsMonoidal g.hom] :
    IsFreeOn t' A G := by
  obtain ⟨u, _, hu⟩ := h
  exact ⟨g.hom ≫ u, inferInstance, fun d => isIso_comp_act (g.hom.app d) (hu d)⟩

/-- A functor that is isomorphic to the functor of free modules. -/
theorem of_iso_right (h : IsFreeOn t A G) (g : G ≅ G') [NatTrans.IsMonoidal g.hom] :
    IsFreeOn t A G' := by
  obtain ⟨u, _, hu⟩ := h
  exact ⟨u ≫ Functor.whiskerRight g.hom (forget A), inferInstance, fun d =>
    isIso_comp_hom_act (hu d) (g.hom.app d)⟩

/-- The free modules on a composed functor. -/
theorem comp (h : IsFreeOn t A G) {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D']
    (K : D' ⥤ D) [K.LaxMonoidal] : IsFreeOn (K ⋙ t) A (K ⋙ G) := by
  obtain ⟨u, _, hu⟩ := h
  refine ⟨Functor.whiskerLeft K u ≫ (Functor.associator K G (forget A)).inv, inferInstance,
    fun d => ?_⟩
  exact isIso_comp_id_act (hu (K.obj d))

/-- The free generators of the values of a functor of free modules. -/
theorem exists_family (h : IsFreeOn t A G) :
    ∃ x : ∀ d, t.obj d ⟶ (G.obj d).obj.A, (∀ d, IsIso (x d ▷ A ≫ (G.obj d).obj.a)) ∧
      (∀ {d d' : D} (a : d ⟶ d'), t.map a ≫ x d' = x d ≫ (G.map a).hom.f) ∧
      Functor.LaxMonoidal.ε t ≫ x (𝟙_ D) = η[A] ≫ (Functor.LaxMonoidal.ε G).hom.f ∧
      ∀ d d' : D, Functor.LaxMonoidal.μ t d d' ≫ x (d ⊗ d') =
        (x d ⊗ₘ x d') ≫ tensorπ (G.obj d) (G.obj d') ≫ (Functor.LaxMonoidal.μ G d d').hom.f :=
  by
    obtain ⟨u, hmon, hu⟩ := h
    refine ⟨u.app, hu, fun a => u.naturality a, ?_, fun d d' => ?_⟩
    · have e := hmon.unit
      rw [Functor.LaxMonoidal.comp_ε G (forget A), forget_ε] at e
      exact e
    · have e := hmon.tensor d d'
      rw [Functor.LaxMonoidal.comp_μ G (forget A), forget_tensorator] at e
      exact e

/-- The functor of free modules is determined up to isomorphism. -/
theorem exists_iso (h : IsFreeOn t A G) (h' : IsFreeOn t A G') :
    ∃ φ : G ≅ G', NatTrans.IsMonoidal φ.hom := by
  obtain ⟨x, h, h1, h2, h3⟩ := h.exists_family
  obtain ⟨x', h', h1', h2', h3'⟩ := h'.exists_family
  choose f hf using fun d => exists_comp_eq_of_isIso (h d) (G'.obj d) (x' d)
  choose g hg using fun d => exists_comp_eq_of_isIso (h' d) (G.obj d) (x d)
  let e (d : D) : G.obj d ≅ G'.obj d :=
    { hom := f d
      inv := g d
      hom_inv_id := hom_ext_of_isIso (h d) (by
        rw [comp_val, reassoc_of% (hf d), hg, id_val, Category.comp_id])
      inv_hom_id := hom_ext_of_isIso (h' d) (by
        rw [comp_val, reassoc_of% (hg d), hf, id_val, Category.comp_id]) }
  have nat {d d' : D} (a : d ⟶ d') : G.map a ≫ f d' = f d ≫ G'.map a :=
    hom_ext_of_isIso (h d) (by
      rw [comp_val, comp_val, ← reassoc_of% (h1 a), hf, h1', reassoc_of% (hf d)])
  refine ⟨NatIso.ofComponents e nat, ⟨?_, fun d d' => ?_⟩⟩
  · have h4 : IsIso (η[A] ▷ A ≫ (𝟙_ (LocalModules A)).obj.a) := by
      change IsIso (η[A] ▷ A ≫ μ[A])
      rw [MonObj.one_mul]
      infer_instance
    refine hom_ext_of_isIso h4 ?_
    calc η[A] ≫ (Functor.LaxMonoidal.ε G ≫ f (𝟙_ D)).hom.f
        = (η[A] ≫ (Functor.LaxMonoidal.ε G).hom.f) ≫ (f (𝟙_ D)).hom.f := (Category.assoc _ _ _).symm
      _ = (Functor.LaxMonoidal.ε t ≫ x (𝟙_ D)) ≫ (f (𝟙_ D)).hom.f :=
        congrArg (· ≫ (f (𝟙_ D)).hom.f) h2.symm
      _ = η[A] ≫ (Functor.LaxMonoidal.ε G').hom.f := by rw [Category.assoc, hf, h2']
  · refine hom_ext_of_isIso (isIso_tensorHom_tensorπ_act (h d) (h d')) ?_
    have h4 : ((f d).hom.f ⊗ₘ (f d').hom.f) ≫ tensorπ (G'.obj d) (G'.obj d') =
        tensorπ (G.obj d) (G.obj d') ≫ (f d ⊗ₘ f d').hom.f :=
      by
        have e := Functor.LaxMonoidal.μ_natural (forget A) (f d) (f d')
        rw [forget_tensorator, forget_tensorator] at e
        exact e
    change _ ≫ (Functor.LaxMonoidal.μ G d d' ≫ f (d ⊗ d')).hom.f =
      _ ≫ ((f d ⊗ₘ f d') ≫ Functor.LaxMonoidal.μ G' d d').hom.f
    rw [comp_val, comp_val, Category.assoc, ← reassoc_of% (h3 d d'), hf, h3', Category.assoc,
      ← reassoc_of% h4, tensorHom_comp_tensorHom_assoc, hf, hf]

open scoped Obj in
/-- Braided functors preserve free modules. -/
theorem map {P' : Type u₃} [Category.{v₃} P'] [MonoidalCategory P']
    [BraidedCategory P'] [HasCoequalizers P']
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorRight X)] (h : IsFreeOn t A G)
    (hA : IsSeparableAlgebraObject A) (F : P ⥤ P') [F.Braided]  :
    letI := mapBraided F hA
    IsFreeOn (t ⋙ F) (F.obj A) (G ⋙ CatLib.LocalModules.map F A) := by
  obtain ⟨u, _, hu⟩ := h
  let _ := mapBraided F hA
  let w : forget A ⋙ F ⟶ CatLib.LocalModules.map F A ⋙ forget (F.obj A) := 𝟙 (forget A ⋙ F)
  have hw := isMonoidal_of_isLaxLift (isLaxLift_map F hA) w
    (inferInstanceAs (NatTrans.IsMonoidal (𝟙 (forget A ⋙ F))))
  obtain ⟨u', hu', hu''⟩ := exists_isMonoidal_comp u (CatLib.LocalModules.map F A)
    (forget (F.obj A)) F w (𝟙 (t ⋙ F))
  refine ⟨u', hu', fun d => ?_⟩
  have h1 : u'.app d = F.map (u.app d) :=
    (hu'' d).trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [h1]
  exact isIso_map_act F (hu d)

/-- Free modules over isomorphic algebras. -/
theorem restrictScalars (h : IsFreeOn t A G) {A' : P} [MonObj A'] [IsCommMonObj A'] (f : A' ⟶ A)
    [IsMonHom f] [IsIso f] :
    letI := restrictScalarsBraided f
    IsFreeOn t A' (G ⋙ LocalModules.restrictScalars f) := by
  obtain ⟨u, _, hu⟩ := h
  let _ := restrictScalarsBraided f
  let w : forget A ⋙ 𝟭 P ⟶ LocalModules.restrictScalars f ⋙ forget A' :=
    (forget A).rightUnitor.hom
  have h0 : NatTrans.IsMonoidal (forget A).rightUnitor.hom := inferInstance
  have hw := isMonoidal_of_isLaxLift (S := restrictScalarsForgetLaxMonoidal f)
    (isLaxLift_restrictScalars f) w h0
  obtain ⟨u', hu', hu''⟩ := exists_isMonoidal_comp u (LocalModules.restrictScalars f) (forget A')
    (𝟭 P) w t.rightUnitor.inv
  refine ⟨u', hu', fun d => ?_⟩
  have h1 : u'.app d = u.app d :=
    (hu'' d).trans ((Category.id_comp _).trans (Category.comp_id _))
  have h2 : u.app d ▷ A' ≫ ((LocalModules.restrictScalars f).obj (G.obj d)).obj.a =
      t.obj d ◁ f ≫ u.app d ▷ A ≫ (G.obj d).obj.a :=
    (whisker_exchange_assoc (u.app d) f _).symm
  have := hu d
  rw [h1]
  exact Eq.mpr (congrArg IsIso h2) (IsIso.comp_isIso' inferInstance (hu d))

section Stage

variable [HasCoequalizers (LocalModules A)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open scoped Obj

/-- Free modules over an algebra of free modules are free modules over its underlying algebra. -/
theorem stage (h : IsFreeOn t A G) {B : LocalModules A} [MonObj B] [IsCommMonObj B]
    {K : D ⥤ LocalModules B} [K.LaxMonoidal] (h' : IsFreeOn G B K) :
    letI := flattenBraided A (CommMon.mk B)
    IsFreeOn t ((forget A).obj B) (K ⋙ flattenLocal A (CommMon.mk B)) := by
  obtain ⟨g, _, hg⟩ := h
  obtain ⟨u, _, hu⟩ := h'
  let _ := flattenBraided A (CommMon.mk B)
  let w := forgetFlatten A (CommMon.mk B)
  have hw : NatTrans.IsMonoidal w := forgetFlatten_monoidal A (CommMon.mk B)
  obtain ⟨u', hu', hu''⟩ := exists_isMonoidal_comp u (flattenLocal A (CommMon.mk B)) (forget ((forget A).obj B))
    (forget A) w g
  refine ⟨u', hu', fun d => ?_⟩
  have h1 : u'.app d = g.app d ≫ (u.app d).hom.f :=
    (hu'' d).trans (congrArg (g.app d ≫ ·) (Category.comp_id _))
  rw [h1]
  exact isIso_flattenLocal_act (hg d) (hu d)

end Stage

/-- The tensor product of two functors of free modules. -/
theorem tensor (h : IsFreeOn t A G) {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D']
    {s : D' ⥤ P} [s.LaxMonoidal] {K : D' ⥤ LocalModules A} [K.LaxMonoidal] (h' : IsFreeOn s A K) :
    IsFreeOn (t.prod s ⋙ MonoidalCategory.tensor P) A
      (G.prod K ⋙ MonoidalCategory.tensor (LocalModules A)) := by
  obtain ⟨u, _, hu⟩ := h
  obtain ⟨u', _, hu'⟩ := h'
  obtain ⟨w, hw, hw'⟩ := exists_isMonoidal_tensor (forget A) u u'
  refine ⟨w, hw, fun d => ?_⟩
  have h1 := isIso_tensorHom_tensorπ_act (hu d.1) (hu' d.2)
  rw [hw' d.1 d.2, forget_tensorator]
  exact h1

/-- The free module functor is a functor of free modules. -/
theorem free {t : D ⥤ P} [t.Monoidal] (h : ∀ d, Centralizes (t.obj d) A) :
    IsFreeOn t A (freeOn t A h) :=
  ⟨freeUnit t h, inferInstance, fun d => isIso_freeGen_whiskerRight_act (t.obj d) (h d)⟩

end IsFreeOn

end CatLib.FusionCategory.RelativeProduct
