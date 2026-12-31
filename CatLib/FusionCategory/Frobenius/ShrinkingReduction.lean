/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:42:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkingPoints
public import CatLib.FusionCategory.Frobenius.ProjectiveCenter

/-! # Reducing the endpoint relation to a point on the special fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Shrinking

open Filter Topology
open scoped unitInterval

variable {α : Type} {u : Ultrafilter α} {R S : Type} [CommRing R] [CommRing S]

variable {ℓ : α → I → S →+* ℂ} {V : ValuationSubring ℂ} {j : R →+* S} {g : RingAut S}

theorem reduce_inertia (int : j.IsIntegral) (cont : ∀ i a, Continuous (fun t => ℓ i t a))
    (base : ∀ x, j x ∈ settles u ℓ V.toSubring)
    (endpoints : ∀ i a, ℓ i 1 (g a) = ℓ i 0 a) :
    ∃ θ : S →+* IsLocalRing.ResidueField V, Inert θ g := by
  obtain ⟨ψ,inertia,b⟩ := inert int cont base endpoints
  let f := (ψ.comp j).codRestrict V.toSubring b
  have bound (x) : ψ x ∈ V := by
    have t : (V.subtype.comp f).IsIntegralElem (ψ x) := (int x).map ψ
    have v : IsIntegral V (ψ x) := t.of_comp
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral v
    exact hy ▸ y.property
  let q := ψ.codRestrict V.toSubring bound
  exact ⟨(IsLocalRing.residue V).comp q,fun a =>
    congrArg (IsLocalRing.residue V) (Subtype.ext (inertia a))⟩

variable {D U T : Subring R} {l : α → I → T →+* ℂ} {aut : RingAut U}

def limits (u : Ultrafilter α) (l : α → I → T →+* ℂ) (V : ValuationSubring ℂ) : Subring R :=
  (settles u l V.toSubring).map T.subtype

theorem limits_iff (x : T) : x.val ∈ limits u l V ↔ x ∈ settles u l V.toSubring := by
  constructor
  · rintro ⟨y,h,e⟩
    exact (show y = x from Subtype.ext e) ▸ h
  exact fun h => ⟨x,h,rfl⟩

theorem restriction (d : D ≤ U) (t : U ≤ T)
    (int : ∀ x ∈ U, IsIntegral D x) (cont : ∀ i a, Continuous (fun s => l i s a))
    (base : D ≤ limits u l V)
    (endpoints : ∀ i a, l i 1 (Subring.inclusion t (aut a)) = l i 0 (Subring.inclusion t a)) :
    ∃ θ : U →+* IsLocalRing.ResidueField V, Inert θ aut := by
  let ℓ := fun i s => (l i s).comp (Subring.inclusion t)
  have h : (Subring.inclusion d).IsIntegral := fun x =>
    RingHom.IsIntegralElem.of_map (g := U.subtype) Subtype.val_injective (int _ x.2)
  refine reduce_inertia (ℓ := ℓ) (u := u) h
    (fun i a => cont i _) (fun x => ?_) endpoints
  exact (limits_iff (u := u) (l := l) (V := V) (Subring.inclusion (d.trans t) x)).mp
    (base x.2)

theorem valuation {B : Type} [CommRing B] [IsLocalRing B] [Algebra B ℂ] (p : ℕ)
    (bad : ¬ IsUnit (p:B)) :
    ∃ V : ValuationSubring ℂ, (∀ x, algebraMap B ℂ x ∈ V) ∧
      (p : IsLocalRing.ResidueField V) = 0 := by
  obtain ⟨V,h,w⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap B ℂ)
  refine ⟨V,h,?_⟩
  rw [← map_natCast (IsLocalRing.residue V),IsLocalRing.residue_eq_zero_iff]
  change ¬ IsUnit (p:V)
  intro unit
  apply bad
  apply IsUnit.of_map ((algebraMap B ℂ).codRestrict V.toSubring h)
  rw [map_natCast]
  exact unit

end Shrinking

end CatLib.Frobenius.External.Companion.Specialization
