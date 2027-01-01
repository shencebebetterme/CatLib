/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:35:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ScaleInertia

/-! # Conjugacy and generation of the inertia image
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k K E U : Type} [Field k] [Field K] [Algebra k K] [Fintype E] [Field U]
    {a y : E → Kˣ} {L : IntermediateField k K} {n m : ℕ}
    {f : ∀ i, Flag k (values a) i n} {i : Choice E} {Z : Set E} {c : E → k}
variable {g h : Gal(K/(fieldOf k a))}
variable {j : k →+* U} {ψ : charts (weight a) L i →+* U}

theorem FixesPoint.iff_act (s : Stable (action (fieldOf k a)) (charts (weight a) L i)) :
    FixesPoint ψ g ↔ ∀ z, ψ (s.action g z) = ψ z := by
  constructor
  · exact fun u z => (u _ _ rfl).symm
  intro t z w e
  rw [show w = s.action g z from Subtype.ext e.symm,t]

theorem FixesPoint.power (v : FixesPoint ψ g)
    (s : Stable (action (fieldOf k a)) (charts (weight a) L i)) (r : ℕ) :
    FixesPoint ψ (g ^ r) := by
  rw [FixesPoint.iff_act s] at v ⊢
  induction r with
  | zero => simp
  | succ r ih =>
    intro z
    rw [pow_succ,map_mul,RingAut.mul_apply,ih,v]

theorem FixesPoint.inv_mul_conj {θ : charts (weight a) L i →+* U}
    (v : FixesPoint ψ g) (w : FixesPoint θ h)
    (s : Stable (action (fieldOf k a)) (charts (weight a) L i))
    (t : Gal(K/(fieldOf k a))) (u : ∀ z, θ (s.action t z) = ψ z) :
    FixesPoint θ (h⁻¹ * (t*g*t⁻¹)) := by
  rw [FixesPoint.iff_act s] at v w ⊢
  intro x
  rw [← w (s.action _ x),← RingAut.mul_apply,← map_mul,mul_inv_cancel_left,
    map_mul,map_mul,RingAut.mul_apply,RingAut.mul_apply,u,v,← u,← RingAut.mul_apply,
    ← map_mul,mul_inv_cancel,map_one,RingAut.one_apply]

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [IsGalois (fieldOf k a) L]
    (A : Layer m a y L f)

variable [IsAlgClosed k] [IsAlgClosed K] [FiniteDimensional (fieldOf k a) L]

theorem Layer.conjugate_at {d : E} (cross : Crosses a Z d) (u : Above L i Z c g)
    (v : Above L i Z c h) (e : A.phase d g = A.phase d h) :
    ∃ t : Gal(K/(fieldOf k a)), ∀ z ∈ L, (h⁻¹ * (t*g*t⁻¹)) z = z := by
  obtain ⟨ψ,u,x⟩ := u
  obtain ⟨θ,v,b⟩ := v
  obtain ⟨t,q⟩ := A.transitive u v
  refine ⟨t,A.inertia_injective v (x.inv_mul_conj b (A.stable i) t q) cross ?_⟩
  rw [map_mul,A.phase_conj,e,← map_mul,inv_mul_cancel,map_one]

theorem Layer.inertia_generated {d : E} (cross : Crosses a Z d) (u : Above L i Z c g)
    (v : Above L i Z c h) (prim : IsPrimitiveRoot (A.phase d g) m) :
    ∃ (t : Gal(K/(fieldOf k a))) (r : ℕ), ∀ z ∈ L, (h⁻¹ * (t*g^r*t⁻¹)) z = z := by
  have : NeZero m := ⟨A.pos.ne'⟩
  obtain ⟨r,_,e⟩ := prim.eq_pow_of_pow_eq_one (A.phase_pow d h)
  obtain ⟨ψ,f,w⟩ := u
  obtain ⟨t,h⟩ := A.conjugate_at cross ⟨ψ,f,w.power (A.stable i) r⟩ v
    ((map_pow _ _ _).trans e)
  exact ⟨t,r,h⟩


variable {Q : Type} [Group Q] {π : Gal(K/(fieldOf k a)) →* Q}

theorem Layer.image_at (through : ∀ t : Gal(K/(fieldOf k a)), (∀ z ∈ L, t z = z) → π t = 1)
    {d : E} (cross : Crosses a Z d) (u : Above L i Z c g) (v : Above L i Z c h)
    (e : A.phase d g = A.phase d h) : ∃ b, π h = b * π g * b⁻¹ := by
  obtain ⟨t,w⟩ := A.conjugate_at cross u v e
  have q := through _ w
  rw [map_mul,map_inv,map_mul,map_mul,map_inv,inv_mul_eq_one] at q
  exact ⟨_,q⟩

theorem Layer.image_generated (through : ∀ t : Gal(K/(fieldOf k a)), (∀ z ∈ L, t z = z) → π t = 1)
    {d : E} (cross : Crosses a Z d) (u : Above L i Z c g) (v : Above L i Z c h)
    (prim : IsPrimitiveRoot (A.phase d g) m) : ∃ b r, π h = b * π g ^ (r : ℕ) * b⁻¹ := by
  obtain ⟨t,r,w⟩ := A.inertia_generated cross u v prim
  have q := through _ w
  rw [map_mul,map_inv,map_mul,map_mul,map_inv,map_pow,inv_mul_eq_one] at q
  exact ⟨_,_,q⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
