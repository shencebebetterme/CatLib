/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:08:07 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Pointed
public import CatLib.TwoCategory.StateSum.Pointed.Fields

/-! # Pointed amplitudes as closed diagrams

Use the positive or inverse pentagon modification at every simplex,
close that 2-cell in the scalar Gray skeleton, then compose the closed
surfaces at the vacuum. The orientation of a simplex determines the
modification. Front and back closures give the same result independently
of that orientation. The twist is an inserted coupon in the untwisted
skeleton and the tetrahedral basis vectors are the distinguished ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Skeleton
open CategoryTheory Pointed.Pentagon
open scoped Pseudofunctor.StrongTrans Classical
variable {G A V : Type*} [Group G] [CommGroup A] (M : Model G A) (g : FieldData V G)

/-- Four consecutive degrees indexing the face of the pentagon. -/
def degrees (A : Type*) (c : Cell V) : Quad G A :=
  (((⟨g (c.v 0) (c.v 1)⟩,⟨g (c.v 1) (c.v 2)⟩),⟨g (c.v 2) (c.v 3)⟩),⟨g (c.v 3) (c.v 4)⟩)

/-- In this skeleton the two routes are the unique arrow between their
endpoints. A component in either direction is therefore an endomorphism. -/
def coupon (c : Cell V) :
    (short G A).app (degrees g A c) ⟶ (short G A).app (degrees g A c) :=
  if c.pos then M.pentagon.hom.as.app (degrees g A c)
  else M.pentagon.inv.as.app (degrees g A c)

/-- An inverse component has inverse scalar by the modification inverse law. -/
theorem inv_app (q : Quad G A) :
    (M.pentagon.inv.as.app q : A) = (M.pentagon.hom.as.app q : A)⁻¹ := by
  apply mul_left_cancel (a := (M.pentagon.hom.as.app q : A))
  rw [mul_inv_cancel]
  exact congrArg (fun m : short G A ⟶ short G A => m.as.app q) M.pentagon.hom_inv_id

/-- The oriented 10j scalar is the front closure of the corresponding coupon. -/
theorem front_coupon (c : Cell V) :
    ((surface G A).front (coupon M g c) : A) = weight M g c := by
  rw [front]
  unfold coupon weight orient
  split
  · rfl
  · exact inv_app M _

/-- Back closure gives the same oriented weight. -/
theorem back_coupon (c : Cell V) :
    ((surface G A).back (coupon M g c) : A) = weight M g c := by
  rw [← (surface G A).spherical_iff.mp (spherical G A)]
  exact front_coupon M g c

/-- A vacuum diagram is a 2-endomorphism of the identity at the tensor unit. -/
abbrev Vacuum (G A : Type*) [Group G] [CommGroup A] :=
  𝟙 (gray G A).unit ⟶ 𝟙 (gray G A).unit

/-- Compose the spherical closures by vertical composition at the vacuum. -/
def network : Chain V → Vacuum G A
  | [] => 𝟙 (𝟙 (gray G A).unit)
  | c :: C => (surface G A).front (coupon M g c) ≫ network C

theorem network_append (C D : Chain V) :
    network M g (C ++ D) = network M g C ≫ network M g D := by
  induction C with
  | nil => exact (Category.id_comp _).symm
  | cons c C ih => simp only [List.cons_append, network, ih, Category.assoc]

/-- The value of the composite vacuum diagram is the whole pointed amplitude. -/
theorem network_eq (C : Chain V) :
    (network M g C : A) = amplitude M C g := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change ((surface G A).front (coupon M g c) : A) * (network M g C : A) =
      weight M g c * amplitude M C g
    rw [front_coupon, ih]

variable [Fintype G] [Fintype V] {k : Type*} [Field k]

/-- The normalized pointed state sum is the sum of closed vacuum diagrams
over the legal colourings, with the same vertex normalization. -/
theorem Z_eq_network (M : Model G kˣ) (C : Chain V) :
    Z M C = ((Fintype.card G : k) ^ Fintype.card V)⁻¹ *
      ∑ g : Color C G, (network M g.val C : kˣ).val := by
  simp only [network_eq, Z]

end CatLib.TwoCategory.StateSum.Skeleton
