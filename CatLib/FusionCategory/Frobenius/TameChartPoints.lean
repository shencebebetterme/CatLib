/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:15:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartFields

/-! # Inertia at geometric points of a normalized chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {F L T : IntermediateField k K} {D S : Subring K} {x : K}

/-- Point inertia on the normalized chart after a choice of base field. -/
def NoInertia (F L : IntermediateField k K) (D : Subring K) : Prop :=
  ∀ (E : Type) [Field E] (ψ : normRing D L →+* E) (g : Gal(K/F)),
    (∀ u v : normRing D L, g u.val = v.val → ψ u = ψ v) →
      ∀ x ∈ L, g x = x

theorem NoInertia.congr (e : normRing D L = normRing S L) (h : NoInertia F L D) :
    NoInertia F L S := by
  unfold NoInertia at *
  rwa [e] at h

theorem over (le : F ≤ T) (g : Gal(K/T)) : ∃ h : Gal(K/F), ∀ a, h a = g a := by
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower F T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨g.restrictScalars F,fun _ => rfl⟩

theorem extend_base {J : Type} {z : J → K} (g : Gal(K/F)) (fix : ∀ j, g (z j) = z j) :
    ∃ h : Gal(K/(adjoin k (range z))), ∀ a, h a = g a := by
  let h : Gal(K/(adjoin k (range z))) :=
    { g.toRingEquiv with
      commutes' := by
        rintro ⟨x,hx⟩
        change g x = x
        induction hx using IntermediateField.adjoin_induction with
        | mem _ m => obtain ⟨j,rfl⟩ := m; exact fix j
        | algebraMap c => exact g.commutes (⟨_,F.algebraMap_mem c⟩ : F)
        | add _ _ _ _ u v => rw [map_add,u,v]
        | mul _ _ _ _ u v => rw [map_mul,u,v]
        | inv _ _ h => rw [map_inv₀,h] }
  exact ⟨h,fun _ => rfl⟩

variable [Algebra F L] [IsScalarTower F L K] [FiniteDimensional F L] [IsGalois F L]

omit [Algebra F L] [IsScalarTower F L K] [FiniteDimensional F L] [IsGalois F L] in
theorem NoInertia.free (h : NoInertia F L D)
    (s : Stable (action F) (normRing D L)) :
    FreeAction.Free s.action.range (normRing D L) := by
  rintro E _ ψ ⟨_,g,rfl⟩ fix
  have eq := h E ψ g (fun u v e => by
    rw [show v = s.action g u from Subtype.ext e.symm]
    exact (fix u).symm)
  exact Subtype.ext (RingEquiv.ext fun u => Subtype.ext (eq u.val u.2.1))

theorem galois_above (a : F ≤ T) (b : T ≤ L) :
    let _ := (IntermediateField.inclusion b).toRingHom.toAlgebra
    FiniteDimensional T L ∧ IsGalois T L := by
  let _ := (IntermediateField.inclusion b).toRingHom.toAlgebra
  let _ := (IntermediateField.inclusion a).toRingHom.toAlgebra
  have : IsScalarTower F T L := IsScalarTower.of_algebraMap_eq fun x => by
    apply (algebraMap L K).injective
    exact (IsScalarTower.algebraMap_apply F L K x).symm
  exact ⟨FiniteDimensional.right F T L,IsGalois.tower_top_of_isGalois F T L⟩

variable [IsAlgClosed K] [Algebra.IsAlgebraic F K] {p : ℕ} [Fact p.Prime]
    [CharP k p] [CharP K p] [PerfectRing k p] {J : Type} [Fintype J] {z : J → K}
    {b : MvPolynomial J k}

theorem NoInertia.coordinates (free : NoInertia (adjoin k (range z)) L D)
    (coord : Parameters (algebraMap k K) z D b)
    (a : F ≤ adjoin k (range z)) (u : adjoin k (range z) ≤ L) :
    Coordinates p z (normRing D L) := by
  let _ := (IntermediateField.inclusion u).toRingHom.toAlgebra
  have : IsScalarTower (adjoin k (range z)) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := (IntermediateField.inclusion a).toRingHom.toAlgebra
  have : IsScalarTower F (adjoin k (range z)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Algebra.IsAlgebraic.tower_top (K := F) (A := K) (adjoin k (range z))
  obtain ⟨fin,gal⟩ := galois_above a u
  let s := chart_stable (L := L) coord.normal.le
  have := chart_finite s
  have sub : D ≤ L.toSubring := coord.normal.le.trans
    (show (adjoin k (range z)).toSubring ≤ _ from u)
  apply coord.coordinates sub (free.free s)
  intro x eq
  exact layer_fixed x.2.1 (fun g => congrArg Subtype.val (eq (s.action.rangeRestrict g)))

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
