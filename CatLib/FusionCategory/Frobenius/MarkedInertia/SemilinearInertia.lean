/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:07:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.CoefficientStep

/-! # Transport of an inertia point under a semilinear automorphism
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

namespace CoeffStep
variable (u : CoeffStep x τ F)
include u

theorem conjugated (g : Gal(K/(fieldOf k (units h hn)))) :
    ∃ a : Gal(K/(fieldOf k (units h hn))), ∀ v : K, a (F v) = F (g v) := by
  let b := F.symm.trans (g.toRingEquiv.trans F)
  have s (z) : b (algebraMap k K z) = algebraMap k K z := by
    change F (g (F.symm _)) = _
    rw [u.symm.scalar,show g (algebraMap k K _) = _ from
      (g.restrictScalars k).commutes (τ.symm z),u.scalar,τ.apply_symm_apply]
  let v : Gal(K/k) := { b with commutes' := s }
  have r (j) : v (x j) = x j := by
    change F (g (F.symm _)) = _
    rw [u.symm.coord,fixed_coords h hn,u.coord]
  let z : group k x ⊥ := ⟨v,1,r⟩
  obtain ⟨a,t⟩ := restrict_ordered h hn z r
  refine ⟨a,fun w => ?_⟩
  have m : F (g (F.symm (F w))) = a (F w) := congrArg (fun e => e.val (F w)) t
  rwa [F.symm_apply_apply,eq_comm] at m

theorem transport (e : ∀ v : K, a (F v) = F (g v)) (rat : ∀ b, τ (c b) = c b)
    (v : Above (⊤ : IntermediateField k K) i Z c g) :
    Above (⊤ : IntermediateField k K) i Z c a := by
  obtain ⟨ψ,point,fix⟩ := v
  let f := u.symm.transfer (h := h) (hn := hn) i
  refine ⟨τ.toRingHom.comp (ψ.comp f),⟨point.nonzero,?_,?_⟩,?_⟩
  · intro b z eq
    have t : (f z).val = algebraMap k K (τ.symm b) :=
      (congrArg F.symm eq).trans (u.symm.scalar b)
    change τ (ψ (f z)) = b
    rw [point.scalar _ _ t]
    exact τ.apply_symm_apply b
  · intro s b hb z eq
    have t : (f z).val = (units h hn (i s).val / units h hn b).val :=
      (congrArg F.symm eq).trans (u.symm.ratio_fixed _ _)
    change τ (ψ (f z)) = leadingRatio Z c (i s).val b
    rw [point.ratio s b hb _ t,RingHom.id_apply,leadingRatio]
    split <;> simp only [map_zero,map_div₀,rat]
  intro b d h
  have t : g (f b).val = (f d).val := by
    change g (F.symm b.val) = F.symm d.val
    apply F.injective
    rw [← e,F.apply_symm_apply,F.apply_symm_apply,h]
  exact congrArg τ (fix _ _ t)

end CoeffStep

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
