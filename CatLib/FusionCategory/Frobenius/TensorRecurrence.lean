/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:46:38 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ExpansionMultiples
public import CatLib.FusionCategory.Frobenius.UniformChambers

/-! # Tensoring recurrent coefficient systems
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


theorem tensor_unit {a : End ℂ V} {b : End ℂ W} (h : IsUnit a) (t : IsUnit b) :
    IsUnit (TensorProduct.map a b) :=
  (End.isUnit_iff _).mpr (TensorProduct.map_bijective ((End.isUnit_iff _).mp h)
    ((End.isUnit_iff _).mp t))

theorem tensor_relation {a b u : End ℂ V} {x y v : End ℂ W}
    (h : u*a = b*u) (t : v*x = y*v) :
    TensorProduct.map u v * TensorProduct.map a x =
      TensorProduct.map b y * TensorProduct.map u v := by
  rw [← TensorProduct.map_mul,← TensorProduct.map_mul,h,t]

theorem tensor_returns (h : Returns σ R) (t : Returns σ T) :
    Returns σ (R.tprod T) := by
  obtain ⟨i,p,u,a,j⟩ := h
  obtain ⟨k,q,v,b,l⟩ := t
  refine ⟨i*k,mul_pos p q,_,tensor_unit (a.pow k) (b.pow i),fun g => ?_⟩
  have e := return_multiple l i g
  rw [mul_comm k i] at e
  exact tensor_relation (return_multiple j k g) e

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem tensor_cont (a : PlaceContinuous κ.toRingHom R)
    (b : PlaceContinuous κ.toRingHom T) : PlaceContinuous κ.toRingHom (R.tprod T) :=
  a.bilinear b (TensorProduct.mapBilinear (RingHom.id ℂ) V W V W)

omit [FiniteDimensional ℂ W] in
theorem tensor_recurrent (a : RecurrentAt κ A) (b : RecurrentAt κ B) :
    RecurrentAt κ (A.tprod B) := by
  obtain ⟨R,h,rfl,k⟩ := a
  obtain ⟨T,t,rfl,l⟩ := b
  refine ⟨_,tensor_cont h t,rfl,?_⟩
  filter_upwards [k,l] with f u v
  intro p D σ e
  exact tensor_returns (u p D σ e) (v p D σ e)

omit [FiniteDimensional ℂ W] in
theorem tensor_good (a : RecurrentPlaces A) (b : RecurrentPlaces B) :
    RecurrentPlaces (A.tprod B) := by
  obtain ⟨P,i,h⟩ := a
  obtain ⟨Q,j,k⟩ := b
  exact ⟨P ∪ Q,i.union j,fun ℓ _ κ t =>
    tensor_recurrent (h ℓ κ fun x w => t x (.inl w)) (k ℓ κ fun x w => t x (.inr w))⟩

omit [FiniteDimensional ℂ V] in
theorem tensor_varies (A : Representation ℂ G V) {B : Point κ → Representation ℂ G W}
    (h : VariesAction B) : VariesAction (fun φ => A.tprod (B φ)) := by
  intro g z
  have m : Varies (fun φ => B φ g) := Varies.hom (h g)
  exact (m.map (TensorProduct.mapBilinear (RingHom.id ℂ) V W V W (A g))).map
    (LinearMap.applyₗ z)

end CatLib.Frobenius.Growth.Torus
