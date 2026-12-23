/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:54:20 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial
public import CatLib.TensorCategory.ExactSequence.Central.Algebra
public import CatLib.TensorCategory.Module.ExactCenter

/-! # Centrality and the kernel of the functor to the relative center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeCenter
section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
local notation "U" => 𝟙_ (RelativeCenter F)
local notation "A" => rightObj b U
local notation "P" => adjointObj a U

attribute [local instance] FusionCenter.centerRigid
/-- A full lift of the kernel containing the induced central algebra.
The tensor subcategory is the essential image of the lift. -/
def Central : Prop :=
  ∃ S : ObjectProperty (Center C), IsTensorSubcategory S ∧ S (A) ∧
    (∀ X Y, S X → S Y → ∀ f : X.1 ⟶ Y.1, ∃ g : X ⟶ Y, g.f = f) ∧
    ∀ X, tensorKernel F X ↔ ∃ Z, S Z ∧ Nonempty (Z.1 ≅ X)

include k in
theorem kernel_full {X Y : Center C} (x : tensorKernel (push F) X)
    (y : tensorKernel (push F) Y) (f : X.1 ⟶ Y.1) : ∃ g : X ⟶ Y, g.f = f := by
  obtain ⟨g,e⟩ := full_trivial k x y (F.map f)
  change g.f = F.map f at e
  refine ⟨⟨f, fun T => ?_⟩,rfl⟩
  apply F.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ F X.1 T)).mp
  apply (cancel_mono (Functor.OplaxMonoidal.δ F T Y.1)).mp
  have w := g.comm T
  rw [e] at w
  simp only [push,RelativeHalfBraiding.ofTensorFunctor,RelativeHalfBraiding.mapCrossing_hom,
    Functor.LaxMonoidal.μ_natural_left_assoc,assoc,Functor.OplaxMonoidal.δ_natural_right,
    F.map_comp] at w ⊢
  exact w


@[instance_reducible] def tensorCenter : TensorCategory k (Center C) := by
  let : LocallyFinite k (Center C) := {
    hom_finite := fun _ _ => inferInstance
    finite_length := HasFiniteLength.of_faithful_exact k (Center.forget C) }
  let : IsMultitensorCategory k (Center C) := { }
  let : IsTensorCategory k (Center C) := {
    unit_scalars := Center.scalarEnd k _ (IsTensorCategory.unit_scalars (k := k) (C := C)) }
  exact { }

omit [IsTensorFunctor k F] in
include a b in
theorem normal_push_iff :
    IsNormalTensorFunctor (push F) ↔ tensorKernel (push F) (A) := by
  let := tensorCenter k (C := C)
  let := tensor (F := F) k
  exact IsNormalTensorFunctor.iff_right k (liftAdjunction a).2 (liftRight b).2

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
local notation "U" => 𝟙_ (RelativeCenter F)
local notation "A" => rightObj b U
local notation "P" => adjointObj a U

attribute [local instance] FusionCenter.centerRigid
set_option maxHeartbeats 650000 in
include a in
/-- Take the largest trivial part of the induction of X. On forgetting,
its map to X induces a bijection on unit vectors by the two adjunctions. -/
theorem kernel_surjective (n : IsNormalTensorFunctor (push F)) (X : C)
    (t : tensorKernel F X) : ∃ Z, tensorKernel (push F) Z ∧ Nonempty (Z.1 ≅ X) := by
  obtain ⟨I,i⟩ := CentralEnd.finiteAdjunction k C
  obtain ⟨Z,j,_,m,z,lift⟩ := n (I.obj X)
  let q := j.f ≫ i.counit.app X
  have h : IsSumOfTensorUnits (F.obj Z.1) := IsSumOfTensorUnits.map (forget F) z
  have eq (v : U ⟶ (push F).obj Z) :
      inductionHomEquiv a U i X (v ≫ (push F).map j) = v.f ≫ F.map q := by
    rw [inductionHomEquiv_apply]
    change (v.f ≫ F.map j.f) ≫ _ = _
    unfold q
    rw [assoc,F.map_comp]
  have bij : Function.Bijective (fun p : 𝟙_ D ⟶ F.obj Z.1 => p ≫ F.map q) := by
    constructor
    · intro x y e
      have sur := full_trivial k («P» := U) IsSumOfTensorUnits.unit z
      obtain ⟨u,hu⟩ := sur x
      obtain ⟨v,hv⟩ := sur y
      change u.f = x at hu
      change v.f = y at hv
      subst x y
      change u.f ≫ F.map q = v.f ≫ F.map q at e
      rw [← eq,← eq] at e
      rw [(cancel_mono ((push F).map j)).mp ((inductionHomEquiv a U i X).injective e)]
    · intro p
      obtain ⟨v,w⟩ := lift ((inductionHomEquiv a U i X).symm p)
      exact ⟨v.f,by dsimp only; rw [← eq,w,Equiv.apply_symm_apply]⟩
  let := h.isIso_of_vectors t _ bij
  have : Mono q := F.mono_of_mono_map inferInstance
  have : Epi q := F.epi_of_epi_map inferInstance
  let := isIso_of_mono_of_epi q
  exact ⟨Z,z,⟨asIso q⟩⟩

set_option maxHeartbeats 650000 in
include a in
theorem central_iff (n : IsNormalTensorFunctor F) :
    Central k b ↔ IsNormalTensorFunctor (push F) := by
  let := CentralEnd.finiteTensor k C
  let := tensor (F := F) k
  constructor
  · rintro ⟨S,_,s,full,_⟩
    apply (normal_push_iff k a b).mpr
    apply (trivial_iff k («P» := (push F).obj (A))
      ((IsNormalTensorFunctor.iff_right k a b).mp n)).mpr
    intro f
    obtain ⟨g,h⟩ := full _ _ s s (b.homEquiv _ _ f)
    refine ⟨(rightEquiv b U A).symm g,?_⟩
    change (b.homEquiv _ _).symm g.f = f
    rw [h,Equiv.symm_apply_apply]
  · intro h
    let := (liftRight b).2.isLeftAdjoint
    let := (liftAdjunction a).2.isRightAdjoint
    let : IsTensorFunctor k (push F) := { exactSeq := fun _ e => e.map_of_exact _ }
    refine ⟨tensorKernel (push F),TensorFunctor.kernel k _, (normal_push_iff k a b).mp h,
      fun _ _ x y => kernel_full k x y,fun X => ⟨kernel_surjective k a h X,?_⟩⟩
    rintro ⟨Z,z,⟨i⟩⟩
    exact (IsSumOfTensorUnits.map (forget F) z).iso (F.mapIso i)

end RelativeCenter
end CatLib
