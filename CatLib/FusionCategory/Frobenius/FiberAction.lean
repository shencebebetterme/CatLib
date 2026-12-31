/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:50:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AnalyticPoints
public import CatLib.FusionCategory.Frobenius.OpenEtale
public import CatLib.FusionCategory.Frobenius.GeometricLifts
public import Mathlib.Topology.Homotopy.Lifting

/-! # Regular coverings of complex points -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem regular {f : Y → X} [MulAction G Y] (loc : IsLocalHomeomorph f)
    (sur : Surjective f) (cont : ∀ g : G, Continuous fun y : Y => g • y)
    (orbit : ∀ y z, f y = f z ↔ ∃ g : G, g • z = y)
    (free : ∀ g : G, ∀ y : Y, g • y = y → g = 1) : IsQuotientCoveringMap f G := by
  refine ⟨loc.isOpenMap.isQuotientMap loc.continuous sur,⟨cont⟩,fun {y z} => orbit y z,?_⟩
  intro y
  obtain ⟨e,hy,rfl⟩ := loc y
  refine ⟨e.source,e.open_source.mem_nhds hy,fun g => ?_⟩
  rintro ⟨_,⟨z,hz,rfl⟩,hg⟩
  exact free _ _ (e.injOn hg hz ((orbit _ _).mpr ⟨g,rfl⟩))

namespace Point

variable {B D S : Type} [CommRing B] [CommRing D] [CommRing S]
    [Algebra B D] [Algebra B S] [Algebra B ℂ] {H : Subgroup (RingAut S)}

def Preserves (B : Type) [CommRing B] [Algebra B S] (H : Subgroup (RingAut S)) : Prop :=
  ∀ (g : H) (b : B), g.val (algebraMap B S b) = algebraMap B S b

def Preserves.automorphism (h : Preserves B H) (g : H) : S →ₐ[B] S :=
  { g.val.toRingHom with commutes' := h g }

@[instance_reducible]
def Preserves.action (h : Preserves B H) : MulAction H (Point B S) where
  smul g x := map (h.automorphism g⁻¹) x
  one_smul _ := ext fun _ => rfl
  mul_smul _ _ _ := ext fun _ => rfl

theorem Preserves.regular {f : Point B S → X} (h : Preserves B H)
    (loc : IsLocalHomeomorph f) (sur : Surjective f)
    (orbit : ∀ x y, f x = f y ↔ ∃ g : H, ∀ a, y.hom (g.val a) = x.hom a)
    (free : ∀ (g : H) (x : Point B S), (∀ a, x.hom (g.val a) = x.hom a) → g = 1) :
    let _ := h.action
    IsQuotientCoveringMap f H := by
  let _ := h.action
  refine Specialization.regular loc sur (fun g => (map (h.automorphism g⁻¹)).continuous)
    (fun x y => ?_) (fun g x eq => ?_)
  · rw [orbit]
    constructor
    · rintro ⟨g,e⟩
      refine ⟨g⁻¹,ext fun a => ?_⟩
      change y.hom (((g⁻¹)⁻¹).val a) = _
      rw [inv_inv]
      exact e a
    rintro ⟨g,rfl⟩
    exact ⟨g⁻¹,fun _ => rfl⟩
  exact inv_eq_one.mp (free g⁻¹ x fun a => congrArg (fun z => hom z a) eq)

theorem same (fin : Finite H) (x y : Point B S)
    (e : ∀ s : S, (∀ g : H, g.val s = s) → x.hom s = y.hom s) :
    ∃ g : H, ∀ a, y.hom (g.val a) = x.hom a := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  exact Affine.conjugate_lifts (G := H) (fun s => IsLocallyConstant.of_discrete _)
    x.hom.toRingHom y.hom.toRingHom e

variable [Algebra D S] [IsScalarTower B D S]

theorem onto [IsDomain S] [Algebra.IsIntegral D S] (inj : Injective (algebraMap D S)) :
    Surjective (res B D S) := by
  intro x
  obtain ⟨l,e⟩ := Affine.extend_to_integral inj x.hom.toRingHom
  refine ⟨mk { l with commutes' := fun b => ?_ },ext (fun a => e a)⟩
  change l _ = _
  rw [IsScalarTower.algebraMap_apply B D S,e]
  exact x.hom.commutes b

end Point

end CatLib.Frobenius.External.Companion.Specialization
