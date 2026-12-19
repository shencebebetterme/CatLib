/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:57:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Dominance
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.CategoryTheory.Abelian.TensorCoefficient

/-! # The largest quotient supported on the unit slice -/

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
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)

section
variable {P : N ⥤ M} (a : P ⊣ slice T)
include a

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem unit_factor (Z : N) (m : M) :
    Function.Bijective (fun g : (slice T).obj (P.obj Z) ⟶ (slice T).obj m =>
      a.unit.app Z ≫ g) := by
  have e : (fun g : (slice T).obj (P.obj Z) ⟶ (slice T).obj m => a.unit.app Z ≫ g) =
      (a.homEquiv Z m) ∘ (sliceHom T _ m).symm := by
    funext g
    rw [Function.comp_apply,a.homEquiv_unit,← sliceHom_apply,LinearEquiv.apply_symm_apply]
  rw [e]
  exact (a.homEquiv _ _).bijective.comp (sliceHom T _ _).symm.bijective

theorem unit_epi (Z : N) : Epi (a.unit.app Z) := by
  let := RingCategory.simpleUnit (C := C) k
  let : PreservesFiniteColimits (slice T) := (T.tensor.property.2 (𝟙_ C)).1
  let : PreservesFiniteLimits (slice T) := T.preservesFiniteLimits_right _
  let : (slice T).Additive := Functor.additive_of_preserves_binary_products _
  apply epi_of_injective_precomp_simple _ (LocallyFinite.finite_length (k := k) _)
  intro i f g eq
  by_contra ne
  obtain ⟨m,sm,u,nu⟩ := (LocallyFinite.finite_length (k := k) (P.obj Z)).exists_simple_map
    (slice T) (f - g) (sub_ne_zero.mpr ne)
  let : Simple ((slice T).obj m) := T.simple_pair (split_of_isAlgClosed C k) _ _
  let := isIso_of_hom_simple nu
  apply ne
  apply (cancel_mono (inv u)).mp
  apply (unit_factor T a Z m).1
  change a.unit.app Z ≫ f = a.unit.app Z ≫ g at eq
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv u) eq).trans (Category.assoc _ _ _))

end

omit [IsAlgClosed k] in
theorem slice_right_adjoint : (slice T).IsRightAdjoint := by
  let : PreservesFiniteLimits (slice T) := T.preservesFiniteLimits_right _
  let : (slice T).Linear k := (T.tensor.property.2 (𝟙_ C)).2
  let : (slice T).Additive := Functor.additive_of_preserves_binary_products _
  exact FiniteLeftAdjoint.isRightAdjoint k _

/-- Right exact functors whose values lie in the unit slice. -/
def OnSlice (F : RightExactLinearFunctor k M N) : Prop :=
  ∀ m, (slice T).essImage (F.obj.obj m)

/-- An epimorphism with the universal property of the largest quotient
in the subcategory of endofunctors of M. -/
def LargestSliceQuotient {F G : RightExactLinearFunctor k M N} (p : F ⟶ G) : Prop :=
  Epi p ∧ OnSlice T G ∧ ∀ (H : RightExactLinearFunctor k M N), OnSlice T H →
    ∀ f : F ⟶ H, ∃ g : G ⟶ H, p ≫ g = f
omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem largest_of_components {F G : RightExactLinearFunctor k M N} (p : F ⟶ G)
    (epi : ∀ m, Epi (p.hom.app m)) (h : OnSlice T G)
    (factor : ∀ m n (f : F.obj.obj m ⟶ (slice T).obj n),
      ∃ g : G.obj.obj m ⟶ (slice T).obj n, p.hom.app m ≫ g = f) :
    LargestSliceQuotient T p := by
  have ep : Epi p := by
    apply (rightExactLinear k M N).ι.epi_of_epi_map
    change Epi p.hom
    constructor
    intro H f g e
    ext m
    exact (cancel_epi (p.hom.app m)).mp (NatTrans.congr_app e m)
  refine ⟨ep,h,?_⟩
  intro H t f
  have each (m : M) : ∃ g : G.obj.obj m ⟶ H.obj.obj m, p.hom.app m ≫ g = f.hom.app m := by
    obtain ⟨n,⟨u⟩⟩ := t m
    obtain ⟨g,e⟩ := factor m n (f.hom.app m ≫ u.inv)
    exact ⟨g ≫ u.hom,by rw [← Category.assoc,e,Category.assoc,u.inv_hom_id,Category.comp_id]⟩
  choose g eq using each
  refine ⟨ObjectProperty.homMk { app := g, naturality := ?_ },?_⟩
  · intro x y r
    apply (cancel_epi (p.hom.app x)).mp
    rw [← Category.assoc,← p.hom.naturality,Category.assoc,eq,← Category.assoc,eq,f.hom.naturality]
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext eq))

/-- The reflector onto endofunctors supported on the unit slice acts pointwise. -/
theorem exists_largest (F : RightExactLinearFunctor k M N) :
    ∃ (G : RightExactLinearFunctor k M N) (p : F ⟶ G), LargestSliceQuotient T p ∧
      (∃ H : RightExactLinearFunctor k M M, G.obj = H.obj ⋙ slice T) ∧
      ∀ m n (f : F.obj.obj m ⟶ (slice T).obj n),
        ∃ g : G.obj.obj m ⟶ (slice T).obj n, p.hom.app m ≫ g = f := by
  let := slice_right_adjoint T
  let a := Adjunction.ofIsRightAdjoint (slice T)
  let : (slice T).Linear k := (T.tensor.property.2 (𝟙_ C)).2
  let := linear_of_right_adjoint k a
  let G : RightExactLinearFunctor k M N :=
    ⟨F.obj ⋙ (slice T).leftAdjoint ⋙ slice T,rightExactLinear_comp k N F.property
      (rightExactLinear_comp k N ⟨(inferInstance : PreservesFiniteColimits (slice T).leftAdjoint),inferInstance⟩ (T.tensor.property.2 _))⟩
  let p : F ⟶ G := ObjectProperty.homMk (Functor.whiskerLeft F.obj a.unit)
  have fac (m n) := (unit_factor T a (F.obj.obj m) n).2
  let H : RightExactLinearFunctor k M M := ⟨F.obj ⋙ (slice T).leftAdjoint,
    rightExactLinear_comp k M F.property ⟨(inferInstance : PreservesFiniteColimits (slice T).leftAdjoint),inferInstance⟩⟩
  exact ⟨G,p,largest_of_components T p (fun m => unit_epi T a _) (fun m => ⟨_,⟨Iso.refl _⟩⟩) fac,⟨H,rfl⟩,fac⟩

theorem onSlice_iff (F : RightExactLinearFunctor k M N) :
    OnSlice T F ↔ ∃ H : RightExactLinearFunctor k M M, Nonempty (H.obj ⋙ slice T ≅ F.obj) := by
  constructor
  · intro h
    obtain ⟨G,p,⟨ep,_,e⟩,⟨H,u⟩,_⟩ := exists_largest T F
    obtain ⟨s,hs⟩ := e F h (𝟙 F)
    have sp : s ≫ p = 𝟙 G := (cancel_epi p).mp (by rw [← Category.assoc,hs,Category.id_comp,Category.comp_id])
    exact ⟨H,⟨eqToIso u.symm ≪≫ (rightExactLinear k M N).ι.mapIso (⟨s,p,sp,hs⟩ : G ≅ F)⟩⟩
  · rintro ⟨H,⟨e⟩⟩ m
    exact ⟨H.obj.obj m,⟨e.app m⟩⟩

theorem largest_iff_components {F G : RightExactLinearFunctor k M N} (p : F ⟶ G) :
    LargestSliceQuotient T p ↔ Epi p ∧ OnSlice T G ∧
      ∀ m n (f : F.obj.obj m ⟶ (slice T).obj n),
        ∃ g : G.obj.obj m ⟶ (slice T).obj n, p.hom.app m ≫ g = f := by
  constructor
  · rintro ⟨ep,h,e⟩
    obtain ⟨U,q,⟨_,hu,_⟩,_,fac⟩ := exists_largest T F
    obtain ⟨s,rfl⟩ := e U hu q
    refine ⟨ep,h,?_⟩
    intro m n f
    obtain ⟨g,hg⟩ := fac m n f
    exact ⟨s.hom.app m ≫ g,by rw [← Category.assoc]; exact hg⟩
  · rintro ⟨ep,h,fac⟩
    refine largest_of_components T p (fun m => ?_) h fac
    exact ((rightExactLinear k M N).ι ⋙ (evaluation M N).obj m).map_epi p

end CatLib.RelativeSequence
