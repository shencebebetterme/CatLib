/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:03:12 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceSubobject
public import CatLib.TensorCategory.RelativeSequence.SubquotientDominance
public import CatLib.TensorCategory.Distinguished.Duality
public import CatLib.TensorCategory.Module.ActionFirstExact

/-! # The subobject and quotient definitions of relative normality -/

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
variable {A B : Type*} [Category.{v} A] [Category.{v} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]

/-- Definition 3.1(i) at X, in the category of right exact functors. -/
def SubnormalAt (T : DeligneTensorProduct.{v,max (v+1) l} k C M N) (X : B) : Prop :=
  ∃ (Y : B) (p : Y ⟶ X), Mono p ∧ LargestSliceSubobject T ((action B T).map p)

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem NormalAt.of_iso {X Y : B} (e : X ≅ Y) (h : NormalAt T X) : NormalAt T Y := by
  obtain ⟨Z,p,ep,⟨eq,u,fac⟩⟩ := h
  refine ⟨Z,e.inv ≫ p,inferInstance,?_,u,?_⟩
  · rw [Functor.map_comp]
    infer_instance
  intro H t f
  obtain ⟨g,r⟩ := fac H t ((action B T).map e.hom ≫ f)
  exact ⟨g,by rw [Functor.map_comp,Category.assoc,r,← Category.assoc,← Functor.map_comp,
    e.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]⟩

omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem SubnormalAt.of_iso {X Y : B} (e : X ≅ Y) (h : SubnormalAt T X) : SubnormalAt T Y := by
  obtain ⟨Z,p,mp,⟨mq,u,fac⟩⟩ := h
  refine ⟨Z,p ≫ e.hom,inferInstance,?_,u,?_⟩
  · rw [Functor.map_comp]
    infer_instance
  intro H t f
  obtain ⟨g,r⟩ := fac H t (f ≫ (action B T).map e.inv)
  exact ⟨g,by rw [Functor.map_comp,← Category.assoc,r,Category.assoc,← Functor.map_comp,
    e.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]⟩

theorem NormalAt.dual {X : B} (h : NormalAt T X)
    (dual : ∀ Y : B, kernel B T Y → kernel B T (ᘁY)) : SubnormalAt T (ᘁX : B) := by
  obtain ⟨Y,p,ep,l⟩ := h
  obtain ⟨_,y,fac⟩ := (largest_iff_components T _).mp l
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
    (inferInstanceAs (Mono (kernel.ι p))) ep
  let mp : Mono (leftAdjointMate p) := (leftDual_shortExact k _ ex).mono_f
  refine ⟨_,leftAdjointMate p,mp,largest_subobject_of_components ?_ (dual Y y) ?_⟩
  · intro m
    exact (actionRight B ((slice T).obj m)).map_mono (leftAdjointMate p)
  intro m n f
  let a := actionDualAdjunction N (ᘁX : B) X
  obtain ⟨g,hg⟩ := fac n m ((a.homEquiv _ _).symm f)
  refine ⟨(actionDualAdjunction N (ᘁY : B) Y).homEquiv _ _ g,?_⟩
  change (p ⊵ₗ (slice T).obj n) ≫ g = _ at hg
  exact (actionDualAdjunction_left_naturality N p g).symm.trans
    ((congrArg (a.homEquiv _ _) hg).trans (Equiv.apply_symm_apply _ _))

omit [IsAlgClosed k] [FiniteAbelianCategory k N] in
/-- At a projective acting object it is enough to evaluate the subobject
test at projectives of M. The dual action lifts through their covers. -/
theorem SubnormalAt.dual {X : B} [Projective X] (h : SubnormalAt T X)
    (dual : ∀ Y : B, kernel B T Y → kernel B T (Yᘁ))
    (ex : IsExactModuleAction B N) : NormalAt T (Xᘁ : B) := by
  obtain ⟨Y,p,mp,l⟩ := h
  have sq := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact p) mp
    (inferInstanceAs (Epi (cokernel.π p)))
  let ep : Epi (rightAdjointMate p) := (rightDual_shortExact k _ sq).epi_g
  refine ⟨_,rightAdjointMate p,ep,largest_of_components T _ ?_ (dual Y l.2.1) ?_⟩
  · intro m
    exact (actionRight B ((slice T).obj m)).map_epi (rightAdjointMate p)
  intro m n f
  change (Xᘁ : B) ⊙ₗ (slice T).obj m ⟶ (slice T).obj n at f
  let P := Projective.over n
  let : PreservesFiniteColimits (slice T) := (T.tensor.property.2 _).1
  let q := (slice T).map (Projective.π n)
  let : Epi q := (slice T).map_epi _
  let := ex (Xᘁ) (projective_dual X) ((slice T).obj m)
  let t := Projective.factorThru f q
  let a := actionDualAdjunction N X (Xᘁ)
  let b := actionDualAdjunction N Y (Yᘁ)
  obtain ⟨g,hg⟩ := l.projective_factor P m ((a.homEquiv _ _ ) t)
  let r := (b.homEquiv ((slice T).obj m) ((slice T).obj P)).symm g
  have z : ((rightAdjointMate p) ⊵ₗ (slice T).obj m) ≫ r = t := by
    apply (a.homEquiv _ _).injective
    exact (actionDualAdjunction_naturality N p r).trans
      ((congrArg (· ≫ p ⊵ₗ (slice T).obj P) ((b.homEquiv _ _).apply_symm_apply g)).trans hg)
  refine ⟨r ≫ q,?_⟩
  change ((rightAdjointMate p) ⊵ₗ (slice T).obj m) ≫ r ≫ q = _
  rw [← Category.assoc,z]
  exact Projective.factorThru_comp f q

variable [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (e : Extends i T) (ker : ∀ X, kernel B T X → i.essImage X)

include e ker
omit [LinearModuleCategory A M k] in
theorem Extends.subobjects_of_normal (nor : Normal B T) : ∀ X : B, SubnormalAt T X := by
  intro X
  have d (Y : B) (h : kernel B T Y) : kernel B T (ᘁY) :=
    e.kernel_le ((TensorFunctor.image_subcategory k i).dual (ker Y h)).1
  let u := leftDualIso (HasRightDual.exact (X := X)) (LeftRigidCategory.leftDual (Xᘁ)).exact
  exact SubnormalAt.of_iso u.symm ((normal_iff_largest.mp nor (Xᘁ)).dual d)

/-- Lemma 3.3(i),(iii). It suffices to test the largest subobject at
indecomposable injectives. -/
theorem Extends.normal_iff_injectives (dom : IsDominant (action B T))
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    Normal B T ↔ ∀ X : B, Injective X → Indecomposable X → SubnormalAt T X := by
  refine ⟨fun h X _ _ => e.subobjects_of_normal ker h X,?_⟩
  intro h
  apply (e.normal_iff_projectives nz ker).mpr
  intro X proj ind
  let := projective_leftDual X
  have d (Y : B) (hy : kernel B T Y) : kernel B T (Yᘁ) :=
    e.kernel_le ((TensorFunctor.image_subcategory k i).dual (ker Y hy)).2
  have t := h (ᘁX) (injective_of_projective _) (indecomposable_leftDual ind)
  let u := rightDualIso (RightRigidCategory.rightDual (ᘁX : B)).exact (HasLeftDual.exact (Y := X))
  exact NormalAt.of_iso u (t.dual d (ModuleWeight.exact k (e.transitive_of_subquotients dom ta)))

/-- Definition 3.1(i) and (ii) agree in the right exact functor model. -/
theorem Extends.normal_iff_subobjects (dom : IsDominant (action B T))
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    Normal B T ↔ ∀ X : B, SubnormalAt T X :=
  ⟨e.subobjects_of_normal ker,fun h => (e.normal_iff_injectives ker dom ta nz).mpr
    (fun X _ _ => h X)⟩

end CatLib.RelativeSequence
