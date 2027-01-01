/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:36:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RatioPoints

/-! # Limits with prescribed residues along shrinking paths
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Shrinking
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Filter Topology
open scoped unitInterval
variable {α : Type} {u : Ultrafilter α} {V : ValuationSubring ℂ}
    {R : Type} [CommRing R] {D U T : Subring R}
    {l : α → I → T →+* ℂ} {aut : RingAut U}

/-- A residue specified before choosing lifts of the paths. -/
def Residual (u : Ultrafilter α) (V : ValuationSubring ℂ) (f : α → I → ℂ)
    (a : IsLocalRing.ResidueField V) : Prop :=
  ∃ b : V, IsLocalRing.residue V b = a ∧ Converges u f b.val

theorem restriction_residual (d : D ≤ U) (t : U ≤ T)
    (int : ∀ x ∈ U, IsIntegral D x) (cont : ∀ i a, Continuous (fun s => l i s a))
    (base : D ≤ limits u l V)
    (endpoints : ∀ i a, l i 1 (Subring.inclusion t (aut a)) = l i 0 (Subring.inclusion t a)) :
    ∃ θ : U →+* IsLocalRing.ResidueField V, Inert θ aut ∧
      ∀ (x : U) (a : IsLocalRing.ResidueField V),
      Residual u V (fun i s => l i s (Subring.inclusion t x)) a → θ x = a := by
  let ℓ := fun i s => (l i s).comp (Subring.inclusion t)
  let j := Subring.inclusion d
  have h : j.IsIntegral := fun x =>
    RingHom.IsIntegralElem.of_map (g := U.subtype) Subtype.val_injective (int _ x.2)
  obtain ⟨ψ,q,b⟩ := specialize (ℓ := ℓ) (u := u) (T := V.toSubring) h
    (fun i a => cont i _) (fun x =>
      (limits_iff (u := u) (l := l) (V := V) (Subring.inclusion (d.trans t) x)).mp (base x.2))
  let f := (ψ.comp j).codRestrict V.toSubring b
  have bound (x) : ψ x ∈ V := by
    have h : (V.subtype.comp f).IsIntegralElem (ψ x) := (h x).map ψ
    have v : IsIntegral V (ψ x) := h.of_comp
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral v
    exact hy ▸ y.property
  let w := ψ.codRestrict V.toSubring bound
  refine ⟨(IsLocalRing.residue V).comp w,fun a => ?_,?_⟩
  · apply congrArg (IsLocalRing.residue V)
    exact Subtype.ext (tendsto_nhds_unique_of_eventuallyEq (q _ 1) (q _ 0)
      (Eventually.of_forall fun i => endpoints i a))
  rintro x _ ⟨y,rfl,lim⟩
  exact congrArg (IsLocalRing.residue V)
    (show w x = y from Subtype.ext (tendsto_nhds_unique (q x 0) (lim 0)))

end CatLib.Frobenius.External.Companion.Specialization.Shrinking
