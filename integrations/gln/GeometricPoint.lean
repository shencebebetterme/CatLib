/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:20:43 +08:00
-/
import integrations.gln.PointKummer
import AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.GeometricSubgroup
import CatLib.FusionCategory.Frobenius.LocalCocycleTests

/-! # The geometric stabilizer of a lift of an affine point

In the absolute Galois group we use gln's geometric subgroup.
Its action on integral elements is locally constant. A continuous
finite quotient of the stabilizer is determined by finitely many
residues at the point.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Geometric

variable {R L : Type} [CommRing R] [IsDomain R] [Field L]

local notation "Ω" => FractionFieldClosure R
local notation "T" => LocalSystemEquidistribution.Ab R

instance compactGeometric : CompactSpace (G0 R) := by
  have : CompactSpace (FractionFieldGaloisGroup R) := absoluteGaloisCompact_holds _
  exact isCompact_iff_compactSpace.mp closed_G0.isCompact

def act (g : G0 R) : T →+* T :=
  ((g.val.restrictScalars R).toAlgHom.comp (LocalSystemEquidistribution.Ab R).val).toRingHom.codRestrict T fun x =>
    IsIntegral.map (g.val.restrictScalars R).toAlgHom x.property

theorem act_apply (g : G0 R) (x : T) : (act g x).val = g.val x := rfl
theorem act_one (x : T) : act 1 x = x := rfl
theorem act_mul (g h : G0 R) (x : T) : act (g*h) x = act g (act h x) := rfl

theorem local_act (x : T) : IsLocallyConstant fun g => act (R := R) g x := by
  have t := (lc (A := R) x.val).comp_continuous
    (continuous_subtype_val (p := fun g => g ∈ G0 R))
  rw [IsLocallyConstant.iff_exists_open] at t ⊢
  intro g
  obtain ⟨s,o,m,p⟩ := t g
  exact ⟨s,o,m,fun h e => Subtype.ext (p h e)⟩

def inertia (y : T →+* L) : Subgroup (G0 R) where
  carrier := {g | ∀ x, y (act g x) = y x}
  one_mem' _ := rfl
  mul_mem' := by
    intro a b u v x
    rw [act_mul,u,v]
  inv_mem' := by
    intro a u x
    exact (u (act a⁻¹ x)).symm.trans (by rw [← act_mul,mul_inv_cancel,act_one])

theorem closed_inertia (y : T →+* L) : IsClosed (inertia y : Set (G0 R)) := by
  have e : (inertia y : Set (G0 R)) = ⋂ x, {g | y (act g x) = y x} := by
    ext g
    rw [Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun x => isOpen_compl_iff.mp ((local_act x) {a | y a ≠ y x})

instance (y : T →+* L) : CompactSpace (inertia y) :=
  isCompact_iff_compactSpace.mp (closed_inertia y).isCompact

theorem point_of_inertia {k : Type} [Field k] [Algebra k R]
    (y : T →+* AlgebraicClosure k) (z : R →ₐ[k] AlgebraicClosure k)
    (e : ∀ x, y (algebraMap R _ x) = z x)
    {g : G0 R} (hg : g ∈ inertia y) : Frb z 0 g.val :=
  ⟨y,e,fun x b h => by rw [pow_zero,pow_one,← show act g x = b from Subtype.ext h]; exact hg x⟩

theorem point_finite (y : T →+* L) {Q : Type} [Group Q] (f : G0 R →* Q)
    (o : IsOpen (f.ker : Set (G0 R))) :
    ∃ s : Finset T, ∀ g : G0 R, (∀ x ∈ s, y (act g x) = y x) → f g ∈ (inertia y).map f := by
  let H := ((inertia y).map f).comap f
  have cl := (Subgroup.isOpen_mono
    (show f.ker ≤ H from fun a ha => by
      change f a ∈ (inertia y).map f
      rw [show f a = 1 from ha]
      exact Subgroup.one_mem _)
    o).isClosed_compl
  let U (x : T) : Set (G0 R) := {g | y (act g x) ≠ y x}
  have op (x : T) : IsOpen (U x) := (local_act x) {b | y b ≠ y x}
  obtain ⟨s,c⟩ := cl.isCompact.elim_finite_subcover U op (by
    intro g ng
    by_contra bad
    exact ng (show f g ∈ (inertia y).map f from
      ⟨g,by intro x; exact Classical.byContradiction fun u => bad (Set.mem_iUnion.mpr ⟨x,u⟩),rfl⟩))
  refine ⟨s,fun g h => Classical.byContradiction fun t => ?_⟩
  obtain ⟨x,hx,u⟩ := Set.mem_iUnion₂.mp (c (show g ∉ H from t))
  exact u (h x hx)

variable {Q : Type} [Group Q]

theorem stable_set (s : Finset T) : ∃ r : Finset T, s ⊆ r ∧
    ∀ (g : G0 R) (x : T), x ∈ r → act g x ∈ r := by
  let r := s.biUnion fun x => (local_act x).range_finite.toFinset
  have mem (x : T) : x ∈ r ↔ ∃ a ∈ s, ∃ g, act g a = x := by
    simp only [r,Finset.mem_biUnion,Set.Finite.mem_toFinset,Set.mem_range]
  refine ⟨r,fun x hx => (mem x).mpr ⟨x,hx,1,rfl⟩,fun g x hx => ?_⟩
  obtain ⟨a,ha,b,rfl⟩ := (mem _).mp hx
  exact (mem _).mpr ⟨a,ha,g*b,rfl⟩

/-- A single integral element taking value one at the chosen point.
Any conjugate different from it takes value zero there. -/
theorem indicator (y : T →+* L) (sec : ∀ c : L, ∃ x : T, y x = c ∧ ∀ g : G0 R, act g x = x)
    (f : G0 R →* Q) (o : IsOpen (f.ker : Set (G0 R))) :
    ∃ b : T, y b = 1 ∧ (∀ g ∈ inertia y, act g b = b) ∧
      (∀ g : G0 R, y (act g b) ≠ 0 → act g b = b ∧ f g ∈ (inertia y).map f) := by
  choose c h fix using sec
  obtain ⟨s,u⟩ := point_finite y f o
  obtain ⟨r,sub,st⟩ := stable_set s
  let E := r.image y
  let a (x : T) := ∏ z ∈ E.erase (y x), (x - c z) * c (y x - z)⁻¹
  let b := ∏ x ∈ r, a x
  have val : y b = 1 := by
    unfold b a
    simp only [map_prod,map_mul,map_sub,h]
    refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun z hz =>
      mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)
  have prop (g : G0 R) (nz : y (act g b) ≠ 0) :
      act g b = b ∧ f g ∈ (inertia y).map f := by
    have eq (x : T) (hx : x ∈ r) : y (act g x) = y x := by
      by_contra ne
      apply nz
      unfold b
      rw [map_prod,map_prod]
      apply Finset.prod_eq_zero hx
      unfold a
      rw [map_prod,map_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr
        ⟨ne,Finset.mem_image_of_mem y (st g x hx)⟩)
      rw [map_mul,map_sub,fix,map_mul,map_sub,h,sub_self,zero_mul]
    refine ⟨?_,u g fun x hx => eq x (sub hx)⟩
    unfold b
    rw [map_prod]
    apply Finset.prod_bij' (fun x _ => act g x) (fun x _ => act g⁻¹ x)
      (st g) (st g⁻¹) (fun x _ => by rw [← act_mul,inv_mul_cancel,act_one])
      (fun x _ => by rw [← act_mul,mul_inv_cancel,act_one])
    intro x hx
    simp only [a,map_prod,map_mul,map_sub,fix,eq x hx]
  exact ⟨b,val,fun g hg => (prop g (by rw [show y (act g b) = _ from hg b,val]; exact one_ne_zero)).1,prop⟩

end Geometric
end CatLib.Frobenius.Gln
