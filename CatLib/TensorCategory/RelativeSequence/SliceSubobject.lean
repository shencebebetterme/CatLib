/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:02:10 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.NormalQuotient
public import CatLib.CategoryTheory.Linear.FiniteCopowerFunctor

/-! # Projective probes for the largest subobject on the unit slice -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 600000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {C M N : Type*}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

/-- The subobject test in Etingof–Gelaki, Definition 3.1(i). -/
def LargestSliceSubobject (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    {F G : RightExactLinearFunctor k M N} (p : G ⟶ F) : Prop :=
  Mono p ∧ OnSlice T G ∧ ∀ (H : RightExactLinearFunctor k M N), OnSlice T H →
    ∀ f : H ⟶ F, ∃ g : H ⟶ G, g ≫ p = f

variable {F G : RightExactLinearFunctor k M N} {p : G ⟶ F}

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem largest_subobject_of_components (mono : ∀ m, Mono (p.hom.app m)) (h : OnSlice T G)
    (factor : ∀ m n (f : (slice T).obj n ⟶ F.obj.obj m),
      ∃ g : (slice T).obj n ⟶ G.obj.obj m, g ≫ p.hom.app m = f) :
    LargestSliceSubobject T p := by
  have mp : Mono p := by
    apply (rightExactLinear k M N).ι.mono_of_mono_map
    change Mono p.hom
    constructor
    intro H f g e
    ext m
    exact (cancel_mono (p.hom.app m)).mp (NatTrans.congr_app e m)
  refine ⟨mp,h,?_⟩
  intro H t f
  have each (m : M) : ∃ g : H.obj.obj m ⟶ G.obj.obj m, g ≫ p.hom.app m = f.hom.app m := by
    obtain ⟨n,⟨u⟩⟩ := t m
    obtain ⟨g,e⟩ := factor m n (u.hom ≫ f.hom.app m)
    exact ⟨u.inv ≫ g,by rw [Category.assoc,e,u.inv_hom_id_assoc]⟩
  choose g eq using each
  refine ⟨ObjectProperty.homMk { app := g, naturality := ?_ },?_⟩
  · intro x y r
    apply (cancel_mono (p.hom.app y)).mp
    rw [Category.assoc,eq,Category.assoc,p.hom.naturality,← Category.assoc,eq,f.hom.naturality]
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext eq))

open FiniteCopower Opposite
omit [IsAlgClosed k] [FiniteAbelianCategory k N] in
/-- At a projective input, the natural transformation test detects
every morphism from the unit slice. -/
theorem LargestSliceSubobject.projective_factor (h : LargestSliceSubobject T p)
    (m : M) [Projective m] (n : M) (f : (slice T).obj n ⟶ F.obj.obj m) :
    ∃ g : (slice T).obj n ⟶ G.obj.obj m, g ≫ p.hom.app m = f := by
  let J := slice T
  let : J.Additive := T.tensor.additiveRight _
  let : J.Linear k := (T.tensor.property.2 _).2
  let V := (linearCoyoneda k M).obj (op m)
  let (x : M) : Module.Finite k (V.obj x) := inferInstanceAs (Module.Finite k (m ⟶ x))
  let : PreservesFiniteColimits V := linearCoyoneda_preservesFiniteColimits_of_projective k m
  let H : RightExactLinearFunctor k M N := ⟨ofFunctor k V (J.obj n),
    ⟨(inferInstance : PreservesFiniteColimits (ofFunctor k V (J.obj n))),inferInstance⟩⟩
  have t : OnSlice T H := fun x => ⟨obj k (V.obj x) n,⟨FiniteCopower.mapIso k (V.obj x) n J
    (Iso.refl _) (LinearEquiv.refl k (V.obj x))⟩⟩
  let : F.obj.Linear k := F.property.2
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let d (x : M) : V.obj x →ₗ[k] (J.obj n ⟶ F.obj.obj x) :=
    (Linear.leftComp k _ f).comp (F.obj.mapLinearMap k)
  let a : H ⟶ F := ObjectProperty.homMk {
    app := fun x => desc k (d x)
    naturality := by
      intro x y u
      apply FiniteCopower.hom_ext k
      intro v
      change ι k _ _ v ≫ (ofFunctor k V (J.obj n)).map u ≫ desc k (d y) =
        ι k _ _ v ≫ desc k (d x) ≫ F.obj.map u
      rw [ι_ofFunctor_map_assoc,ι_desc,ι_desc_assoc]
      change f ≫ F.obj.map (v ≫ u) = (f ≫ F.obj.map v) ≫ F.obj.map u
      rw [F.obj.map_comp,Category.assoc] }
  obtain ⟨b,e⟩ := h.2.2 H t a
  refine ⟨ι k (V.obj m) (J.obj n) (𝟙 m) ≫ b.hom.app m,?_⟩
  rw [Category.assoc,show b.hom.app m ≫ p.hom.app m = desc k (d m) from
    NatTrans.congr_app (congrArg (fun z => z.hom) e) m,ι_desc]
  change f ≫ F.obj.map (𝟙 m) = f
  rw [F.obj.map_id,Category.comp_id]
end CatLib.RelativeSequence
