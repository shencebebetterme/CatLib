/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:49:29 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.InterpolableSystems

/-! # Boundary detection through recurrent specializations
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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


theorem recurrent_fan (w : UniformOrdered r) (hr : 0 < r) (hn : 0 < n)
    (s : A.IsSemisimpleRepresentation) (h : RecurrentAt κ A) : FanDetection A := by
  obtain ⟨_,_,m⟩ := w.at_place hr (A := fun _ : Unit => A) (fun _ => hn)
    (fun _ => s) (fun _ => h)
  obtain ⟨_,a⟩ := m ()
  exact a.fan

theorem Interpolation.fan (w : UniformOrdered r) (hr : 0 < r) (hn : 0 < n)
    (h : Interpolation κ σ R k) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom R) : FanDetection (discrete R) := by
  have := ordered_fg r n
  obtain ⟨j,χ,u⟩ := detection_transfer h.varies (intervals r)
  obtain ⟨s,a⟩ := h.roots χ
  have y := (h.time j).detection (u.mpr ((fan_iff _).mp (recurrent_fan w hr hn s a)))
  exact Classical.byContradiction fun bad =>
    t.fan_iterate c bad (k*j) ((fan_iff _).mpr y)

theorem InterpolableAt.fan (h : InterpolableAt κ A) (w : UniformOrdered r)
    (hr : 0 < r) (hn : 0 < n) : FanDetection A := by
  obtain ⟨R,c,rfl,m,a⟩ := h
  obtain ⟨d,test⟩ := w.at_length hn
  obtain ⟨p,hp,b⟩ := Nat.exists_infinite_primes (max m (max ℓ (Nat.card (Equiv.Perm d.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp a
  obtain ⟨f,v,σ,t⟩ := test ℓ κ p b (by omega) W op one
  obtain ⟨k,_,y⟩ := sub v p d σ t ⟨b,by omega⟩ (by omega) (by omega)
  obtain ⟨x⟩ := y 1 Nat.one_pos
  exact x.fan w hr hn t c

theorem Interpolable.fan (h : Interpolable A) (w : UniformOrdered r)
    (hr : 0 < r) (hn : 0 < n) : FanDetection A := by
  obtain ⟨P,i,v⟩ := h
  obtain ⟨ℓ,o,κ,q⟩ := BoundedPlace.finite P i
  exact (v ℓ κ q).fan w hr hn

theorem mixed_fan (w : UniformOrdered r) (hr : 0 < r) (hn : 0 < n)
    (s : A.IsSemisimpleRepresentation) (l : RecurrentPlaces A)
    (t : B.IsSemisimpleRepresentation) (h : VirtuallyAbelian B) :
    FanDetection (A.tprod B) := (mixed hr s l t h).fan w hr hn

omit [FiniteDimensional ℂ V] in
theorem summand_fan (w : UniformOrdered r) (hr : 0 < r) (hn : 0 < n)
    (s : Summand A B) (h : Interpolable B) : FanDetection A :=
  s.fan (h.fan w hr hn)

end CatLib.Frobenius.Growth.Torus
