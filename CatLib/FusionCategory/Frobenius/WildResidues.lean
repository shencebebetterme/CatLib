/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:26:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkWeights
public import CatLib.FusionCategory.Frobenius.OpenRigidity

/-! # Frobenius tests on relations from ramified covers

For an element killed on the quotient it suffices to know the
Frobenius relation modulo wild inertia. Such an error acts trivially
on the coefficients and has zero cocycle value. The closed point
used to test the relation can have arbitrary positive degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000

variable {A B Q U V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U}
  {D : Set B} {q p ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  [T2Space A] [IsTopologicalGroup A] [CompactSpace B]

namespace NormalInclusion

variable (N : NormalInclusion j) {ρ : Representation ℂ A V} {a : A}
local notation "α" => pull ρ j

theorem wild_eigenvector (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    {z : adicCocycles κ.toRingHom α} {l : ℂ}
    (h : (N.coefficients ρ).h1 (κ := κ.toRingHom) (c.comp N.continuous) a (mkClass _ _ z) =
      l • mkClass _ _ z) {x : B} (triv : α x = 1)
    (err : Primary p (((j x)^q)⁻¹ * (a * j x * a⁻¹))) (ne : eval x z ≠ 0) :
    End.HasEigenvector (ρ a) ((q : ℂ) * l) (eval x z) := by
  have k : α (N.action a x) = 1 := by
    change ρ (j _) = 1
    change ρ (j x) = 1 at triv
    rw [N.conjugate,map_mul,map_mul,triv,mul_one,← map_mul,mul_inv_cancel,map_one]
  let y := (x^q)⁻¹ * N.action a x
  have py : Primary p y := by
    apply (N.continuous.isClosedEmbedding N.injective).isInducing.tendsto_nhds_iff.mpr
    simp only [Function.comp_def,map_one,map_pow]
    have e : j y = ((j x)^q)⁻¹ * (a * j x * a⁻¹) := by
      unfold y
      rw [map_mul,map_inv,map_pow,N.conjugate]
    rw [e]
    exact err
  have ty : α y = 1 := by
    unfold y
    have pow : α (x^q) = 1 := by rw [map_pow,triv,one_pow]
    rw [map_mul,k,mul_one,← one_mul (α (x^q)⁻¹),← pow,← map_mul,mul_inv_cancel,map_one,pow]
  have vz : eval y z = 0 := primary_cocycle_zero hp z.val z.property _ py ty
  have r : eval (N.action a x) z = (q : ℂ) • eval x z := by
    have e := law z (x^q) y
    rw [vz,map_zero,zero_add,show x^q*y = N.action a x from mul_inv_cancel_left _ _,
      eval_pow_fixed z triv] at e
    exact e
  rw [CoefficientAction.h1_class,← map_smul] at h
  obtain ⟨v,hv⟩ := representatives h
  have w := hv (N.action a x)
  rw [CoefficientAction.z1_apply,coefficients_act,← MulAut.mul_apply,← map_mul,inv_mul_cancel,
    map_one,k,End.one_apply,sub_self,add_zero,map_smul,r,smul_smul,mul_comm l] at w
  exact ⟨End.mem_eigenspace_iff.mpr w,ne⟩

theorem wild_vanish [FiniteDimensional ℂ V] (hp : ℓ.Coprime p) (c : PlaceContinuous κ.toRingHom ρ)
    {z : adicCocycles κ.toRingHom α} {l : ℂ}
    (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass _ _ z))
    (hq : 1 < q) (large : middleRadius q ≤ ‖l‖)
    {x : B} (triv : α x = 1) {b : B} {n : ℕ} (hn : 0 < n)
    (err : Primary p (((j x)^(q^n))⁻¹ * (j b * a^n * j x * (j b * a^n)⁻¹)))
    (pure : PureAt ρ (j b * a^n)) : eval x z = 0 := by
  by_contra ne
  have w := N.wild_eigenvector hp c (a := j b * a^n) (l := l^n)
    (by rw [map_mul,N.h1_trivial c,one_mul,map_pow]; exact ev.pow_apply n) triv err ne
  have e := pure _ ((Polynomial.mem_roots (ρ _).charpoly_monic.ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (eigenvalue_of_vector w)))
  rw [Nat.cast_pow,← mul_pow,norm_pow] at e
  exact large.not_gt (middleRadius_gt_one_div hq
    ((pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (e.trans (one_pow n).symm)))

end NormalInclusion

namespace FrobeniusMap

variable {ρ τ : Representation ℂ U V} [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]
  [T2Space Q] [FiniteDimensional ℂ V] {m : ℕ} [Fact m.Prime] {μ : ℂ ≃+* PadicAlgCl m}
  {X : Set U} {E : Set (A × ℕ)} (F : FrobeniusMap j k s t)

omit [T2Space U] [CompactSpace Q] in
/-- Purity at one lift per relation gives the bound on the larger group. -/
theorem below_of_relations (a : A) (h : TameKernel p s D) (hp : m.Coprime p) (hq : 1 < q)
    (per : ∀ x ∈ D, ∃ (b : B) (n : ℕ), 0 < n ∧
      Primary p (((j x)^(q^n))⁻¹ * (j b * a^n * j x * (j b * a^n)⁻¹)) ∧
      PureAt ρ (t (j b * a^n)))
    (c : PlaceContinuous μ.toRingHom ρ)
    (rigid : RigidOn k μ ρ) :
    F.source.Below (F.cont c.linHom) a (middleRadius q) := by
  intro l x ev
  obtain ⟨z,rfl⟩ := adicCocycles.onto x
  by_contra! large
  have m := F.mem_range_of_residues h hp z (fun y hy => by
    obtain ⟨b,n,hn,e,u⟩ := per y hy
    refine F.source.wild_vanish hp (F.cont c.linHom) ev hq large ?_ hn e u.adjoint
    change (ρ.linHom ρ) (t (j y)) = 1
    rw [F.commute,h.kill _ hy,map_one,map_one])
  obtain ⟨w,hw⟩ := m
  rw [RigidOn,pull_linHom,continuousRigid_iff] at rigid
  have zero : w = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp rigid _ w.property)
  exact ev.2 (hw.symm.trans (by rw [zero,map_zero]))

/-- Testing any generating set in the kernel suffices. There is
no fixed exponent or degree in this version. -/
theorem exclude_wild (a : A) (h : TameKernel p s D) (hp : ℓ.Coprime p) (hq : 1 < q)
    (pts : ∀ x d, (x,d) ∈ E → (t x)⁻¹ ∈ X)
    (per : ∀ x ∈ D, ∃ (b : B) (n : ℕ), 0 < n ∧
      Primary p (((j x)^(q^n))⁻¹ * (j b * a^n * j x * (j b * a^n)⁻¹)) ∧
      PureAt ρ (t (j b * a^n)))
    (independence : F.source.ComparesFirst κ.toRingHom μ.toRingHom E a (middleRadius q))
    (c : PureSimple k X κ ρ) (d : PureSimple k X μ τ)
    (eq : ∀ x ∈ X, (ρ x).charpoly = (τ x).charpoly)
    (rigid : RigidOn k κ ρ) :
    F.target.Below d.cont.linHom (t a) (middleRadius q) := by
  have poly : MatchingAt E (pull (ρ.linHom ρ) t) (pull (τ.linHom τ) t) := by
    intro x n m
    have e := inverse_of_charpoly (eq _ (pts x n m))
    rw [inv_inv] at e
    exact adjoint_match e
  have same := independence (F.cont c.cont.linHom) (F.cont d.cont.linHom)
    (F.projections c) (F.projections d) (pure pts c) (pure pts d) poly
  apply F.below_descends
  apply NormalInclusion.SameFirst.below F.source same
  exact F.below_of_relations a h hp hq per c.cont rigid

end FrobeniusMap

end CatLib.Frobenius.External.Companion
