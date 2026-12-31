/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:47:15 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TensorRecurrence

/-! # Projecting ordered tests to a direct summand
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}


def Summand (π : Representation ℂ G V) (τ : Representation ℂ G W) : Prop :=
  ∃ (i : V →ₗ[ℂ] W) (p : W →ₗ[ℂ] V), (∀ v, p (i v) = v) ∧
    (∀ g v, i (π g v) = τ g (i v)) ∧ (∀ g w, p (τ g w) = π g (p w))

namespace Summand

theorem refl (π : Representation ℂ G V) : Summand π π :=
  ⟨LinearMap.id,LinearMap.id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem trans (h : Summand π τ) (k : Summand τ η) : Summand π η := by
  obtain ⟨i,p,a,b,c⟩ := h
  obtain ⟨j,q,d,e,f⟩ := k
  exact ⟨j.comp i,p.comp q,fun _ => by simp only [LinearMap.comp_apply,d,a],
    fun _ _ => by simp only [LinearMap.comp_apply,b,e],
    fun _ _ => by simp only [LinearMap.comp_apply,f,c]⟩

theorem pull (h : Summand π τ) {H : Type} [Group H] (a : H →* G) :
    Summand (π.comp a) (τ.comp a) := by
  obtain ⟨i,p,b,c,d⟩ := h
  exact ⟨i,p,b,fun g => c (a g),fun g => d (a g)⟩

theorem of_unit {π τ : Representation ℂ G V}
    {u : End ℂ V} (a : IsUnit u) (m : ∀ g, u * τ g = π g * u) : Summand π τ := by
  obtain ⟨u,rfl⟩ := a
  refine ⟨u.inv,u.val,fun x => ?_,fun g x => ?_,fun g x => DFunLike.congr_fun (m g) x⟩
  · rw [← End.mul_apply,u.val_inv,End.one_apply]
  apply ((End.isUnit_iff _).mp u.isUnit).injective
  rw [← End.mul_apply,u.val_inv,End.one_apply,← End.mul_apply,m,End.mul_apply,
    ← End.mul_apply u.val,u.val_inv,End.one_apply]

theorem semi (h : Summand π τ) (t : τ.IsSemisimpleRepresentation) :
    π.IsSemisimpleRepresentation := by
  obtain ⟨i,p,b,_,c⟩ := h
  exact Disk.Slots.by_images (fun _ : Unit => W) π (fun _ => τ) (fun _ => p)
    (fun _ => c) (fun x => ⟨fun _ => i x,by simpa only [Fintype.sum_unique] using b x⟩)
    (fun _ => t)

theorem detection (h : Summand π τ) {J : Type} {D : J → Set G} (k : Detection D τ) :
    Detection D π := by
  obtain ⟨i,p,a,b,c⟩ := h
  intro z e
  let w : cocycles₁ (Rep.of τ) :=
    ⟨fun g => i (z g),(mem_cocycles₁_iff _).mpr fun g d => by
      rw [(mem_cocycles₁_iff z).mp z.2,map_add,b]⟩
  have t (j) : ∃ v, ∀ g ∈ D j, τ g v - v = w g := by
    obtain ⟨v,m⟩ := e j
    refine ⟨i v,fun g u => ?_⟩
    exact (by rw [← b,← map_sub,m g u]; rfl)
  obtain ⟨v,r⟩ := (H1π_eq_zero_iff w).mp (k w t)
  refine (H1π_eq_zero_iff z).mpr ⟨p v,funext fun g => ?_⟩
  have y : τ g v - v = i (z g) := congrFun r g
  change π g (p v) - p v = _
  rw [← c,← map_sub,y,a]

theorem fan (h : Summand A B) (k : FanDetection B) : FanDetection A :=
  (fan_iff _).mpr (h.detection ((fan_iff _).mp k))

theorem edge (h : Summand A B) {d : Packets n} (k : EdgeSemisimple B d) :
    EdgeSemisimple A d := fun {_ _ _} e => (h.pull (d.edge r e)).semi (k e)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem compatible (h : Summand A B) (s : Hodge.Weighted.System μ V)
    (w : Hodge.Weighted.System μ W) {d : Packets n} (t : Hodge.Compatible w.forms B d) :
    Hodge.Compatible s.forms A d := by
  obtain ⟨e,l⟩ := (Hodge.compatible_iff _ _ _).mp t
  refine (Hodge.compatible_iff _ _ _).mpr ⟨h.edge e,fun z => ?_⟩
  obtain ⟨i,p,a,b,c⟩ := h
  let w : cocycles₁ (Rep.of B) :=
    ⟨fun g => i (z g),(mem_cocycles₁_iff _).mpr fun g g' => by
      rw [(mem_cocycles₁_iff z).mp z.2,map_add,b]⟩
  obtain ⟨u,k⟩ := l w
  refine ⟨fun x => p (u x),?_⟩
  intro m v y f
  obtain ⟨α,β,γ⟩ := k f
  have eq (g x) (h : B g x - x = w g) : A g (p x) - p x = z g := by
    rw [← c,← map_sub,h]
    exact a _
  refine ⟨eq _ _ α,eq _ _ β,?_⟩
  rw [Hodge.Weighted.period] at γ ⊢
  rw [← map_sub,γ,map_sub,lift_map,lift_map]
  exact congrArg₂ (· - ·) (congrArg (lift μ) (funext fun _ => a _))
    (congrArg (lift μ) (funext fun _ => a _))

theorem chambers (h : Summand A B) (s : Hodge.Weighted.System μ V) (t : Chambers μ B) :
    Chambers μ A :=
  ⟨s,fun d => h.compatible s t.system (t.solve d)⟩

end Summand

end CatLib.Frobenius.Growth.Torus
