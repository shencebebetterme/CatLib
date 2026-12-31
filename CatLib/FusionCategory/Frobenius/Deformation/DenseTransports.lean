/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:08:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ProjectiveTrace

/-! # Detect algebraic geometric traces on a dense set of transports

Finite determinant is needed only on the geometric subgroup. No
continuous extension of the chosen operators to the entire arithmetic
group is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Module Topology IsLocalRing
variable {G X K V R D : Type} [Group G] [Group X] [Field K] [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} {j : G →* X} {x y : X} {T U : (End K V)ˣ}

def Transports (j : G →* X) (ρ : Representation K G V) (x : X) (T : (End K V)ˣ) : Prop :=
  ∀ g h, j h = x * j g * x⁻¹ → T.val * ρ g = ρ h * T.val

theorem Transports.geometric (i : Injective j) (ρ : Representation K G V) (g : G) :
    Transports j ρ (j g) (ρ.toHomUnits g) := by
  intro a b e
  have t : g * a = b * g := i (by rw [map_mul,map_mul,e,inv_mul_cancel_right])
  rw [MonoidHom.coe_toHomUnits,← map_mul,t,map_mul]

theorem Transports.mul (n : j.range.Normal) (a : Transports j ρ x T)
    (b : Transports j ρ y U) : Transports j ρ (x*y) (T*U) := by
  intro g h e
  obtain ⟨z,w⟩ := n.conj_mem (j g) (show j g ∈ j.range from ⟨g,rfl⟩) y
  have t : j h = x * j z * x⁻¹ := by rw [e,w]; group
  rw [Units.val_mul,mul_assoc,b _ _ w,← mul_assoc,a _ _ t,mul_assoc]

theorem Transports.pow (n : j.range.Normal) (i : Injective j)
    (a : Transports j ρ x T) (m : ℕ) : Transports j ρ (x^m) (T^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa only [map_one] using geometric i ρ 1
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul n a

theorem constant_value (A : Type) [CommRing A] [Algebra A K] {χ : G →* K} (b : (range χ).Finite) (g : G) :
    IsIntegral A (χ g) := by
  obtain ⟨i,j,l,h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun m : ℕ => χ (g^m)) (fun m => mem_range_self _) b
  have a : χ g ^ (j-i) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero i ((Group.isUnit g).map χ).ne_zero)
    rw [← pow_add,Nat.add_sub_of_le l.le,mul_one,← map_pow,← map_pow,h]
  apply IsIntegral.of_pow (Nat.sub_pos_of_lt l)
  rw [a]
  exact isIntegral_one

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) K]
    [TopologicalSpace X] [IsTopologicalGroup X] [TopologicalSpace G] [IsAlgClosed K]
    [FiniteDimensional K V] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Finite (ResidueField R)] [Fintype D] [DecidableEq D]
    {L : MRep G D R} {ι : R →+* K}

theorem trace_of_dense (e : IsClosedEmbedding j) (n : j.range.Normal)
    (t : Adic L) (c : Coefficients (scalar ι L) ρ)
    (s : ρ.IsIrreducible) (u : 0 < finrank K V) (b : (range (LinearMap.det.comp ρ)).Finite)
    (h : Dense {x | ∃ T, Transports j ρ x T ∧ IsIntegral (ZMod ℓ) (projectiveTrace T)})
    (g : G) : IsIntegral (ZMod ℓ) (LinearMap.trace K V (ρ g)) := by
  choose a w using fun (x : X) (y : G) =>
    show ∃ z, j z = x * j y * x⁻¹ from n.conj_mem _ (show j y ∈ j.range from ⟨y,rfl⟩) x
  have d (y : G) : Continuous (fun x => a x y) := by
    apply e.isInducing.continuous_iff.mpr
    rw [show j ∘ (fun x => a x y) = fun x => x * j y * x⁻¹ from funext fun x => w x y]
    exact (continuous_id.mul continuous_const).mul continuous_inv
  have r {x : X} {T} (v : Transports j ρ x T) : ActsAt a ρ x T := fun y => v _ _ (w x y)
  apply (projectiveTrace_iff (T := ρ.toHomUnits g) u (constant_value (ZMod ℓ) b g)).mp
  refine c.dense_trace t s d (h.mono ?_) (r (Transports.geometric e.injective ρ g))
  rintro x ⟨T,v,f⟩
  exact ⟨T,r v,f⟩

end CatLib.Frobenius.Deformation
