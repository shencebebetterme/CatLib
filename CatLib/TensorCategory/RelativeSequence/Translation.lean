/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:36:45 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularOrbit
public import CatLib.TensorCategory.Module.RegularEvaluation

/-! # Embedding the right translations of a regular extension -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
open scoped CategoryTheory.Prod TensorProduct
open ModuleFunctor


/-- Exterior product with a simple is fully faithful. -/
def exterior_embedding {k : Type l} [Field k] [IsAlgClosed k] {C M N : Type*}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M] [LocallyFinite k M]
    [Abelian N] [Linear k N] (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    (m : M) [Simple m] : (Prod.sectL C m ⋙ T.tensor.obj).FullyFaithful := by
  let s : k ≃ₗ[k] (m ⟶ m) := LinearEquiv.ofBijective
    (LinearMap.id (R := k) (M := k) |>.smulRight (𝟙 m)) (by
      constructor
      · exact smul_left_injective k (id_nonzero m)
      · intro f
        obtain ⟨c,h⟩ := endomorphism_simple_eq_smul_id k f
        exact ⟨c,h⟩)
  let e (X Y : C) := (TensorProduct.rid k (X ⟶ Y)).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl k (X ⟶ Y)) s).trans (T.exteriorHomEquiv X Y m m))
  let F := Prod.sectL C m ⋙ T.tensor.obj
  have eq {X Y : C} (f : X ⟶ Y) : F.map f = e X Y f := by
    change T.tensor.obj.map (f ×ₘ 𝟙 m) = T.exteriorHomEquiv X Y m m (f ⊗ₜ[k] ((1 : k) • 𝟙 m))
    rw [one_smul,T.exteriorHomEquiv_tmul]
  exact { preimage := fun {X Y} f => (e X Y).symm f
          map_preimage := fun f => (eq _).trans (LinearEquiv.apply_symm_apply _ f)
          preimage_map := fun {X Y} f => (congrArg (e X Y).symm (eq f)).trans
            (LinearEquiv.symm_apply_apply _ f) }

/-- Right translations by C, in diagrammatic order. -/
def Translations (B : Type*) [Category.{v} B] [MonoidalCategory B] [MonoidalLeftAction B N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) : Prop :=
  ∃ R : C ⥤ ModuleFunctor B N N, Nonempty R.Monoidal ∧
    ∀ m, Nonempty (R ⋙ ModuleFunctor.forget ⋙ (evaluation N N).obj ((slice T).obj m) ≅
      Prod.sectL C m ⋙ T.tensor.obj)

omit [FiniteAbelianCategory k N] in
/-- Conjugating by a regular orbit produces a fully faithful tensor functor
whose values at the base point are the horizontal slice. -/
theorem Translations.embedding (t : Translations B T)
    (m : M) [Simple m] [(actionRight B ((slice T).obj m)).IsEquivalence] :
    ∃ q : C ⥤ B, Nonempty q.Monoidal ∧ q.Additive ∧ q.Linear k ∧
      Nonempty q.FullyFaithful ∧
      Nonempty (q ⋙ actionRight B ((slice T).obj m) ≅ Prod.sectL C m ⋙ T.tensor.obj) := by
  obtain ⟨R,⟨r⟩,u⟩ := t
  let w := (slice T).obj m
  let F := actionRight B w
  let G := Prod.sectL C m ⋙ T.tensor.obj
  let q := R ⋙ (regularEvaluation (B := B) w).functor
  let v : q ⋙ F ≅ G := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft R (regularEvaluationIso (B := B) w) ≪≫ (u m).some
  let ff := exterior_embedding T m
  let : G.Full := ff.full
  let : G.Faithful := ff.faithful
  let : G.Linear k := (T.tensor.property.1 m).2
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.tensor.property.1 m).1
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let := Functor.Full.of_iso v.symm
  let := Functor.Faithful.of_iso v.symm
  let := Functor.additive_of_iso v.symm
  let : (q ⋙ F).Linear k := Functor.linear_of_iso k v.symm
  let := Functor.Full.of_comp_faithful q F
  let : q.Faithful := ⟨fun {_ _} _ _ h => (q ⋙ F).map_injective (congrArg F.map h)⟩
  refine ⟨q,⟨inferInstance⟩,Functor.additive_of_comp_faithful q F,?_,
    ⟨Functor.FullyFaithful.ofFullyFaithful q⟩,⟨v⟩⟩
  constructor
  intro X Y f c
  apply F.map_injective
  rw [F.map_smul]
  exact (q ⋙ F).map_smul c f

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [i.Monoidal]
    [IsTensorFunctor k i] in
theorem mixed_orbit {q : C ⥤ B} (e : Extends i T) {m : M}
    (u : ∀ X, q.obj X ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,m)) (Y : A) (X : C) :
    Nonempty ((i.obj Y ⊗ q.obj X) ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,Y ⊙ₗ m)) := by
  obtain ⟨R,_,_,_,comm,t⟩ := e.translate X
  let v (n : M) : R.obj ((slice T).obj n) ≅ T.tensor.obj.obj (X,n) :=
    (t (𝟙_ C) n).some ≪≫ (Prod.sectL C n ⋙ T.tensor.obj).mapIso (λ_ X)
  exact ⟨αₗ _ _ _ ≪≫ (actionLeft N (i.obj Y)).mapIso (u X ≪≫ (v m).symm) ≪≫
    (comm _ _).some.symm ≪≫ R.mapIso (e.restrict Y m).some ≪≫ v _⟩

end RelativeSequence
end CatLib
