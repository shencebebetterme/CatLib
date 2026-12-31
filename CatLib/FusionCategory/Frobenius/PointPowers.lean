/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:43:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedLayers

/-! # Inertia exponents after adjoining arrangement roots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    {F L : IntermediateField k K} {D T : Subring K} {g : Gal(K/F)}

def AtPoint (L : IntermediateField k K) (D : Subring K) (g : Gal(K/F)) : Prop :=
  ∃ (U : Type) (_ : Field U) (ψ : normRing D L →+* U),
    ∀ b d : normRing D L, g b.val = d.val → ψ b = ψ d

theorem AtPoint.restrict {M : IntermediateField k K} (a : AtPoint L D g)
    (le : T ≤ D) (sub : M ≤ L) : AtPoint M T g := by
  obtain ⟨U,i,ψ,h⟩ := a
  have b : normRing T M ≤ normRing D L := fun _ t => ⟨sub t.1,integral_le le t.2⟩
  exact ⟨U,i,ψ.comp (Subring.inclusion b),fun u v e =>
    h (Subring.inclusion b u) (Subring.inclusion b v) e⟩

theorem AtPoint.power (a : AtPoint L D g) (s : Stable (action F) (normRing D L)) (m : ℕ) :
    AtPoint L D (g^m) := by
  obtain ⟨U,i,ψ,h⟩ := a
  refine ⟨U,i,ψ,fun b d e => ?_⟩
  induction m generalizing d with
  | zero =>
    rw [pow_zero] at e
    exact congrArg ψ (Subtype.ext e)
  | succ m ih =>
    rw [pow_succ'] at e
    have hv : (g^m) b.val = (s.action (g^m) b).val := rfl
    refine (ih _ hv).trans ?_
    exact h (s.action (g^m) b) d e

variable [IsAlgClosed k]

theorem fixes_roots (pos : 0 < m) (z : Kˣ) (h : z.val ^ m ∈ F) :
    (g^m) z.val = z.val := by
  let u := g z.val / z.val
  have pow : u^m = 1 := by
    unfold u
    rw [div_pow,← map_pow,
      show g (z.val^m) = z.val^m from fixes h g,div_self (pow_ne_zero _ z.ne_zero)]
  have hu : IsIntegral k u := IsIntegral.of_pow pos (by rw [pow]; exact isIntegral_one)
  obtain ⟨c,eq⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k K)).2 ⟨u,hu⟩
  have e : algebraMap k K c = u := congrArg Subtype.val eq
  have fix : g u = u := fixes (e ▸ F.algebraMap_mem c) g
  have t (i : ℕ) : (g^i) z.val = u^i * z.val := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,fix,pow_succ,mul_assoc]
      exact congrArg (_ * ·) (div_mul_cancel₀ _ z.ne_zero).symm
  rw [t,pow,one_mul]

variable {a y : E → Kˣ} {f : ∀ i, Flag k (values a) i n}
    (A : Layer m a y L f) [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K] [IsGalois (fieldOf k a) L]

include A in
theorem Layer.power {u : Gal(K/(fieldOf k a))} {i : Choice E}
    (h : AtPoint L (ring k (weight a) i) u) : ∀ z ∈ L, (u^m) z = z := by
  obtain ⟨U,field,ψ,eq⟩ := h.power (A.stable i) m
  have fix (d) : (u^m) (y d).val = (y d).val := by
    apply fixes_roots A.pos
    rw [← Units.val_pow_eq_pow_val,A.root]
    exact subset_adjoin _ _ (mem_range_self (f := values a) d)
  have axes_fix (j) : (u^m) (values (axes f y i) j) = values (axes f y i) j := by
    rw [values,axes,Flag.coord,Units.val_div_eq_div_val,map_div₀,fix,fix]
  obtain ⟨v,hv⟩ := extend_base (u^m) axes_fix
  intro z t
  rw [← hv]
  exact A.free i U ψ v (fun b d e => eq b d ((hv _).symm.trans e)) _ t

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
