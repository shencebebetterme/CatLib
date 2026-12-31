/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:47:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComplexWitt
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Complex points of an algebra over a ring of constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped TensorProduct

variable (B : Type) [CommRing B]
variable {D : Type} [CommRing D] [Algebra B D]
variable (S : Type) [CommRing S] [Algebra B S] [Algebra B ℂ]

/-- Points with a fixed restriction to the coefficient ring. -/
def Point := S →ₐ[B] ℂ

namespace Point

instance : TopologicalSpace (Point B S) :=
  TopologicalSpace.induced (fun (x : S →ₐ[B] ℂ) (s : S) => x s) inferInstance

variable {B S}

def hom (x : Point B S) : S →ₐ[B] ℂ := x

def mk (x : S →ₐ[B] ℂ) : Point B S := x

@[ext]
theorem ext {x y : Point B S} (h : ∀ a, x.hom a = y.hom a) : x = y :=
  show (x.hom : S →ₐ[B] ℂ) = y.hom from AlgHom.ext h

theorem continuous (a : S) : Continuous (fun x : Point B S => x.hom a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem continuous_iff {T : Type} [TopologicalSpace T] {f : T → Point B S} :
    Continuous f ↔ ∀ a, Continuous (fun x => (f x).hom a) :=
  ⟨fun h a => (continuous a).comp h,fun h => continuous_induced_rng.2 (continuous_pi h)⟩

instance : T2Space (Point B S) :=
  (show Topology.IsEmbedding (fun (x : Point B S) a => x.hom a) from
    ⟨⟨rfl⟩,fun _ _ h => ext (congrFun h)⟩).t2Space

def map (i : D →ₐ[B] S) : C(Point B S, Point B D) :=
  ⟨fun x => mk (x.hom.comp i),continuous_iff.mpr fun a => continuous (i a)⟩

@[simp]
theorem map_hom (i : D →ₐ[B] S) (x : Point B S) (d : D) :
    (map i x).hom d = x.hom (i d) := rfl

variable (B D S) [Algebra D S] [IsScalarTower B D S]

abbrev res : C(Point B S, Point B D) := map (IsScalarTower.toAlgHom B D S)

def change : ℂ ⊗[B] D →ₐ[ℂ] ℂ ⊗[B] S :=
  Algebra.TensorProduct.lTensor ℂ (IsScalarTower.toAlgHom B D S)

theorem change_tmul (c : ℂ) (d : D) :
    change B D S (c ⊗ₜ[B] d) = c ⊗ₜ[B] (algebraMap D S d) :=
  Algebra.TensorProduct.map_tmul _ _ c d

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem change_etale [Module.Finite D S] [Algebra.Etale D S] :
    let _ := (change B D S).toRingHom.toAlgebra
    IsScalarTower ℂ (ℂ ⊗[B] D) (ℂ ⊗[B] S) ∧
    Module.Finite (ℂ ⊗[B] D) (ℂ ⊗[B] S) ∧ Algebra.Etale (ℂ ⊗[B] D) (ℂ ⊗[B] S) := by
  let _ := (change B D S).toRingHom.toAlgebra
  let e : ℂ ⊗[B] S ≃ₐ[ℂ ⊗[B] D] (ℂ ⊗[B] D) ⊗[D] S :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg B ℂ D (ℂ ⊗[B] D) S).symm,
      commutes' x := congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor B D S ℂ) x) }
  exact ⟨IsScalarTower.of_algebraMap_eq' (change B D S).comp_algebraMap.symm,
    Module.Finite.equiv e.symm.toLinearEquiv,Algebra.Etale.of_equiv e.symm⟩

end Point

theorem locally_of_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {f : X → Y} (h : IsCoveringMap f) :
    LocallyPathConnectedSpace X := by
  refine locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr fun x u hu =>
    isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨e,he,_⟩ := h.isLocalHomeomorph y
  have := e.open_target.locallyPathConnectedSpace
  have := e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let v := (Subtype.val : e.source → X) ⁻¹' u
  let a : e.source := ⟨y,he⟩
  have hv : IsOpen v := hu.preimage continuous_subtype_val
  have hxy : JoinedIn u x y := hy
  refine mem_nhds_iff.mpr ⟨_,?_,e.open_source.isOpenMap_subtype_val _ (hv.pathComponentIn a),
    a,mem_pathComponentIn_self hxy.target_mem,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  have hab : JoinedIn v a b := hb
  exact hxy.trans ((hab.map continuous_subtype_val.continuousOn).mono (image_preimage_subset _ _))

theorem paths_of_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [ConnectedSpace X] {f : X → Y} (h : IsCoveringMap f) :
    PathConnectedSpace X := by
  have := locally_of_cover h
  exact PathConnectedSpace.of_locallyPathConnectedSpace

end CatLib.Frobenius.External.Companion.Specialization
