/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:03:12 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.RecouplingTangentGauge
public import CatLib.FusionCategory.Deformation.RecouplingRigidity

/-! # Cohomological criterion for rigidity in the recoupling scheme

For arbitrary finite fusion multiplicities, vanishing of conventional
Davydov–Yetter `H³(A.Space)` makes the derivative of the normalized gauge
orbit map surjective. The statement applies to all dual-number points,
including possible nonreduced directions in the scheme.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §§2 and 7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory Matrix CatLib.Affine CatLib.DavydovYetter
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k]

namespace Recoupling

/-- The forward matrices determine the inverse on the active paths over
any commutative base ring, even with inactive rows and columns. -/
theorem ext_forward {R : Type} [CommRing R] {A B : N.Recoupling R}
    (he : A.forward = B.forward) : A = B := by
  apply ext_blocks he
  have hf (a b c d : I) (p q : Path I M) : A.F a b c d p q = B.F a b c d p q :=
    congrArg (fun f : Blocks I M R => f a b c d p.1 q.1 p.2 q.2) he
  funext a b c d x y
  apply Matrix.ext
  intro j i
  let p : Path I M := (x,i)
  let q : Path I M := (y,j)
  change A.G a b c d p q = B.G a b c d p q
  by_cases h : N.leftValid a b c d p ∧ N.rightValid a b c d q
  · calc
      _ = ∑ t, (∑ s, B.G a b c d s q * B.F a b c d s t) * A.G a b c d p t := by
        simp_rw [B.columns]
        simp [ite_mul, h.2]
      _ = ∑ s, (∑ t, A.F a b c d s t * A.G a b c d p t) * B.G a b c d s q := by
        simp only [Finset.sum_mul, hf]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by
        simp_rw [A.rows]
        simp [ite_mul, ite_and, h.1]
  · have hz (T : N.Recoupling R) : T.G a b c d p q = 0 := by
      by_contra hn
      exact h (T.supportG _ _ _ _ _ _ hn)
    rw [hz A, hz B]

variable (A : N.Recoupling k) (u : TwoCochain (𝟭 A.Space)) (D : N.Recoupling (DualNumber k))

/-- The matrix comparison square over dual numbers. Its constant term is
the identity comparison and its tangent is the categorical coboundary. -/
theorem tangentGauge_intertwines (hD : D.map (residueDual k).toRingHom = A)
    (hu : A.Normalized u) (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D)
    (a b c d x y : I) :
    (N.leftGauge (DualNumber k) a b c d x (A.tangentGauge u)).val *
        (A.map (algebraMap k (DualNumber k))).forward a b c d x y =
      D.forward a b c d x y *
        (N.rightGauge (DualNumber k) a b c d y (A.tangentGauge u)).val := by
  let π := (residueDual k).toRingHom
  let L := N.leftGauge (DualNumber k) a b c d x (A.tangentGauge u)
  let R := N.rightGauge (DualNumber k) a b c d y (A.tangentGauge u)
  let B := A.map (algebraMap k (DualNumber k))
  have hL : π.mapMatrix L.val = 1 := by
    have e := map_leftGauge π (A.tangentGauge u) a b c d x
    rw [A.tangentGauge_reduces, map_one] at e
    exact congrArg Units.val e
  have hR : π.mapMatrix R.val = 1 := by
    have e := map_rightGauge π (A.tangentGauge u) a b c d y
    rw [A.tangentGauge_reduces, map_one] at e
    exact congrArg Units.val e
  have h₀ : π.mapMatrix (L.val * B.forward a b c d x y) =
      π.mapMatrix (D.forward a b c d x y * R.val) := by
    rw [map_mul, map_mul, hL, hR, one_mul, mul_one, ← map_forward π D, hD]
    rfl
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨l,m⟩
  apply TrivSqZeroExt.ext
  · exact congrArg (fun P : SlotPair M k => P (i,j) (l,m)) h₀
  · rw [A.snd_left_mul u hu, A.snd_mul_right u hu D hD]
    exact A.linearized_entry u D h _ _ _ _ _ _ _ _ _ _

/-- Integrating the infinitesimal change of tensorator gives the prescribed
deformation, including its inverse recoupling matrices. -/
theorem tangentGauge_smul (hD : D.map (residueDual k).toRingHom = A)
    (hu : A.Normalized u) (h : -(d₂ (𝟭 A.Space) k u) = A.tangentCochain D) :
    A.tangentGauge u • A.map (algebraMap k (DualNumber k)) = D := by
  apply ext_forward
  funext a b c d x y
  rw [smul_forward, gaugeForward, Slots.changeBasis, A.tangentGauge_intertwines u D hD hu h,
    mul_assoc, Units.val_inv, mul_one]

/-- Conventional cohomological rigidity implies infinitesimal rigidity of
the actual normalized orbit map for every recoupling with these fusion rules. -/
theorem infinitesimallyRigid_of_subsingleton_H3 [Subsingleton (H3 A.Space k)] :
    A.InfinitesimallyRigid := by
  intro D hD
  obtain ⟨v, hv, hu⟩ := A.exists_normalized_primitive D hD
  exact ⟨A.tangentGauge v, A.tangentGauge_reduces v, A.tangentGauge_smul v D hD hu hv⟩

/-- The dual-number calculation is equivalently surjectivity on tangent spaces. -/
theorem tangentSurjective_of_subsingleton_H3 [Subsingleton (H3 A.Space k)] :
    TangentSurjective A.orbitMap (N.gaugeIdentity k) :=
  A.infinitesimallyRigid_iff.mp A.infinitesimallyRigid_of_subsingleton_H3

end Recoupling
end CatLib.FusionMultiplicity.Rules
