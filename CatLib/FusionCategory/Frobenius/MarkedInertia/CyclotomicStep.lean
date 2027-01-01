/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:07:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.SemilinearInertia

/-! # The cyclotomic exponent on the inertia character
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {x : Fin n → K}
    {ι : Type*} {w : Fin n → ι} {Q R : Type} [Group Q] [Group R]
    {π : group k x (colorPerm w) →* Q} {q : stabilizer w →* Q}
    {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0} {m : ℕ}
    {L : IntermediateField k K} {y : Form n → Kˣ}
    {A : Layer m (units h hn) y L (flags h hn)}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → k} {d : Form n}
    {g a : Gal(K/(fieldOf k (units h hn)))}
    {τ : k ≃+* k} {F : K ≃+* K}
    [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]

namespace CoeffStep
variable (u : CoeffStep x (frobeniusEquiv k p) F)
include u

theorem root_power {v : K} (pos : 0 < m) (eq : v^m = 1) : F v = v ^ p := by
  obtain ⟨b,rfl⟩ := scalar_of_pow_one (k := k) pos eq
  exact (u.scalar b).trans (map_pow _ b _)

theorem phase_power (e : ∀ v : K, a (F v) = F (g v))
    (A : Layer m (units h hn) y L (flags h hn)) (d : Form n) :
    A.phase d a = A.phase d g ^ p := by
  let z := (y d).val
  have nz : z ≠ 0 := (y d).ne_zero
  have r : z ^ m = form x d :=
    (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (A.root d))
  have t : (F z / z)^m = 1 := by
    rw [div_pow,← map_pow,r,u.form_fixed,div_self (detect h hn d)]
  obtain ⟨b,q⟩ := scalar_of_pow_one (k := k) A.pos t
  have s : a (F z / z) = F z / z :=
    fixes (q ▸ (fieldOf k (units h hn)).algebraMap_mem b) a
  rw [map_div₀,div_eq_div_iff ((map_ne_zero a).mpr nz) nz] at s
  rw [← u.root_power A.pos (A.phase_pow d g)]
  change a z / z = F (g z / z)
  rw [map_div₀,← e,div_eq_div_iff nz ((map_ne_zero F).mpr nz),s,mul_comm]

variable [IsAlgClosed K] [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]

theorem conjugate_power (e : ∀ v : K, a (F v) = F (g v))
    (z : Shape k Z c d) (rat : ∀ b, frobeniusEquiv k p (c b) = c b)
    (v : Above (⊤ : IntermediateField k K) i Z c g) (r : RealizedAt h hn π q) :
    IsConj (π (ordered h hn g (colorPerm w)) ^ p) (π (ordered h hn a (colorPerm w))) := by
  obtain ⟨m,L,_,_,_,_,y,A,_,t,_⟩ := r
  have v' := lower_point (L := L) (u.transport e rat v)
  obtain ⟨ψ,w₀,m⟩ := lower_point (L := L) v
  have f : Above L i Z c (g^p) := ⟨ψ,w₀,m.power (A.stable i) p⟩
  obtain ⟨b,eq⟩ := A.image_at (t.ordered_map (h := h) (hn := hn)) (z.crosses h hn) f v'
    ((map_pow _ _ _).trans (u.phase_power e A d).symm)
  rw [map_pow] at eq
  exact isConj_iff.mpr ⟨b,eq.symm⟩

end CoeffStep

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
