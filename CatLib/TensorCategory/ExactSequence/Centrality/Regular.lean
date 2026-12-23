/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:07:42 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Orbit

/-! # Recovering the kernel orbit from the flip -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open UnitHom.Small Functor.LaxMonoidal Functor.Monoidal Tannaka
open scoped TensorProduct
universe u v w

namespace KernelOrbit
open TensorExactSequence RelativeCenter
section
variable (k : Type w) [Field k]
    {B : Type u} [Category.{v} B] [FiniteTensorCategory k B]
    {D : Type*} [Category* D] [TensorCategory k D] (J : B ⥤ D) [J.Monoidal]
local notation "W" => J ⋙ UnitHom.Small.functor (C := D) k

variable [a : (J ⋙ UnitHom.Small.functor (C := D) k).Monoidal]
local instance (priority := high) : (W).LaxMonoidal := a.toLaxMonoidal

set_option maxHeartbeats 500000 in
theorem regular_of_span (h : IsFiberFunctor k (W))
    (hf : ∀ r : Representative (W), Submodule.span k (Set.range r.orbit) = ⊤)
    (unit : (ε (W)).hom (1 : k) = coord k _ (ε J))
    (tensor : ∀ (X Y : B) (x : 𝟙_ D ⟶ J.obj X) (y : 𝟙_ D ⟶ J.obj Y),
      (μ (W) X Y).hom (coord k _ x ⊗ₜ[k] coord k _ y) =
        coord k _ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ J X Y)) :
    ∃ (H : Type (max u w)) (_ : Group H) (P : B) (p : 𝟙_ D ⟶ J.obj P)
      (m : H → ∀ X, Module.End k (𝟙_ D ⟶ J.obj X))
      (b : Module.Basis H k (𝟙_ D ⟶ J.obj P)),
      Finite H ∧ (∀ g, b g = m g P p) ∧
      (∀ X, Function.Bijective (fun f : P ⟶ X => p ≫ J.map f)) ∧
      (∀ X v, m 1 X v = v) ∧ (∀ g j X v, m (g*j) X v = m g X (m j X v)) ∧
      (∀ g X Y (f : X ⟶ Y) v, m g Y (v ≫ J.map f) = m g X v ≫ J.map f) ∧
      (∀ g, m g _ (ε J) = ε J) ∧
      ∀ g X Y x y, m g _ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ J X Y) =
        (λ_ _).inv ≫ (m g X x ⊗ₘ m g Y y) ≫ μ J X Y := by
  obtain ⟨r⟩ := Representative.exists_of_fiber (W) h
  let : Module.Finite k ((W).obj r.P) := h.finite _
  let E (X : B) : (𝟙_ D ⟶ J.obj X) ≃ₗ[k] (W).obj X := coord k _
  let t (g : TensorAut (W)) : (W) ⟶ (W) := g.asIso.hom.hom
  let m (g : TensorAut (W)) (X : B) :=
    (E X).symm.toLinearMap ∘ₗ ((t g).app X).hom ∘ₗ (E X).toLinearMap
  have eq (g : TensorAut (W)) (X) (v) : E X (m g X v) = ((t g).app X).hom (E X v) :=
    (E X).apply_symm_apply _
  refine ⟨TensorAut (W),inferInstance,r.P,(E r.P).symm r.point,m,
    (Module.Basis.mk r.orbit_independent (hf r).ge).map (E r.P).symm,r.finite,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g
    rw [Module.Basis.map_apply,Module.Basis.mk_apply]
    change _ = (E r.P).symm (((t g).app _).hom (E r.P ((E r.P).symm r.point)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · intro X
    let e := (r.e X).trans (E X).symm
    suffices (fun f : r.P ⟶ X => (E r.P).symm r.point ≫ J.map f) = e by
      rw [this]
      exact e.bijective
    funext f
    apply (E X).injective
    change coord k _ _ = E X ((E X).symm (r.e X f))
    rw [LinearEquiv.apply_symm_apply,← r.map_point,← map_coord]
    exact congrArg (fun z => (((W).map f).hom z)) ((E r.P).apply_symm_apply r.point)
  · intro X v
    exact (E X).injective ((eq 1 X v).trans rfl)
  · intro g j X v
    apply (E X).injective
    simp only [eq]
    rfl
  · intro g X Y f v
    have nat := ConcreteCategory.congr_hom ((t g).naturality f) (E X v)
    apply (E Y).injective
    simp only [eq]
    change ((t g).app Y).hom (coord k _ _) = coord k _ _
    rw [← map_coord,← map_coord]
    exact nat.trans (congrArg (fun z => (((W).map f).hom z)) (eq g X v).symm)
  · intro g
    apply (E (𝟙_ B)).injective
    change (ε (W)).hom (1 : k) = E (𝟙_ B) (ε J) at unit
    simp only [eq,← unit]
    exact ConcreteCategory.congr_hom g.asIso.hom.isMonoidal.unit (1 : k)
  · intro g X Y x y
    apply (E (X ⊗ Y)).injective
    have w := g.asIso.hom.isMonoidal.tensor X Y
    have e := ConcreteCategory.congr_hom w (E X x ⊗ₜ[k] E Y y)
    rw [eq]
    change ((t g).app _).hom (coord k _ _) = coord k _ _
    rw [← tensor,← tensor]
    change _ = (μ (W) X Y).hom (E X _ ⊗ₜ[k] E Y _)
    simp only [eq]
    exact e

variable [IsAlgClosed k] [CharZero k]

theorem regular (h : IsFiberFunctor k (W)) (hf : LiftsFlip (W))
    (unit : (ε (W)).hom (1 : k) = coord k _ (ε J))
    (tensor : ∀ (X Y : B) (x : 𝟙_ D ⟶ J.obj X) (y : 𝟙_ D ⟶ J.obj Y),
      (μ (W) X Y).hom (coord k _ x ⊗ₜ[k] coord k _ y) =
        coord k _ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ J X Y)) :
    ∃ (H : Type (max u w)) (_ : Group H) (P : B) (p : 𝟙_ D ⟶ J.obj P)
      (m : H → ∀ X, Module.End k (𝟙_ D ⟶ J.obj X))
      (b : Module.Basis H k (𝟙_ D ⟶ J.obj P)),
      Finite H ∧ (∀ g, b g = m g P p) ∧
      (∀ X, Function.Bijective (fun f : P ⟶ X => p ≫ J.map f)) ∧
      (∀ X v, m 1 X v = v) ∧ (∀ g j X v, m (g*j) X v = m g X (m j X v)) ∧
      (∀ g X Y (f : X ⟶ Y) v, m g Y (v ≫ J.map f) = m g X v ≫ J.map f) ∧
      (∀ g, m g _ (ε J) = ε J) ∧
      ∀ g X Y x y, m g _ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ J X Y) =
        (λ_ _).inv ≫ (m g X x ⊗ₘ m g Y y) ≫ μ J X Y := by
  apply regular_of_span k J h _ unit tensor
  intro r
  let : Module.Finite k ((W).obj r.P) := h.finite _
  simpa only [show ⇑(r.basis hf) = r.orbit from funext (r.basis_apply hf)] using
    (r.basis hf).span_eq

end
variable (k : Type w) [Field k] {C : Type u} {D : Type*} [Category.{v} C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

variable [IsAlgClosed k] [CharZero k] {L : D ⥤ C} (a : L ⊣ F)

include a in
set_option maxHeartbeats 450000 in
theorem exists_of_normal (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)
    (c : IsNormalTensorFunctor (push F)) :
    ∃ (H : Type (max u w)) (_ : Group H), Finite H ∧ Nonempty (KernelOrbit k F H) := by
  let p := TensorFunctor.kernel k F
  let := p.isMonoidal
  let := p.finiteTensorCategory k
  let := p.isTensorFunctor_inclusion k
  let i := (tensorKernel F).ι
  let s := TensorExactSequence.of_kernel n d
  let W := fiber k (i := i) (F := F)
  let : W.Monoidal := s.fiberMonoidal k
  let h := s.isFiber k
  let hf : LiftsFlip W := s.lifts_flip k a c
  have unit : (ε W).hom (1 : k) = coord k _ (ε (i ⋙ F)) := by
    change (functor k).map (ε (i ⋙ F)) (unitMap k 1) = _
    rw [unitMap_apply,one_smul,map_coord,id_comp]
  obtain ⟨H,gr,P,q,m,b,fin,orbit,rep,one,mul,nat,un,tens⟩ :=
    regular k (i ⋙ F) h hf unit (fiber_tensor k (i := i) (F := F))
  refine ⟨H,gr,fin,⟨{
    move := fun g _ x => m g ⟨_,x⟩
    one := fun {X} x => one ⟨X,x⟩
    mul := fun g j {X} x => mul g j ⟨X,x⟩
    natural := fun g {X Y} x y f => nat g ⟨X,x⟩ ⟨Y,y⟩ (ObjectProperty.homMk f)
    unit := ?_
    tensor := ?_
    P := P.obj
    trivial := P.property
    point := q
    represents := fun X x => (rep ⟨X,x⟩).comp
      ((tensorKernel F).fullyFaithfulι.homEquiv (X := P) (Y := ⟨X,x⟩)).symm.bijective
    basis := b
    orbit := orbit }⟩⟩
  · intro g
    have e : ε (i ⋙ F) = ε F := by
      rw [comp_ε]
      change ε F ≫ F.map (𝟙 _) = _
      rw [F.map_id,comp_id]
    specialize un g
    erw [e] at un
    exact un
  · intro g X Y x y v l
    specialize tens g ⟨X,x⟩ ⟨Y,y⟩ v l
    have e : μ (i ⋙ F) ⟨X,x⟩ ⟨Y,y⟩ = μ F X Y := by
      rw [comp_μ]
      change μ F X Y ≫ F.map (𝟙 _) = _
      rw [F.map_id,comp_id]
    rw [e] at tens
    exact tens

end KernelOrbit
end CatLib
