/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:29:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ProjectiveDetection
public import CatLib.HopfAlgebra.Quantum.TwistedElementary
public import CatLib.RepresentationTheory.ElementaryWeights
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Rank

/-! # Rank bounds for twisted grouplikes from defining representations -/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra HopfAlgebra Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem SmallDegree.rank_le {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    {p d : ℕ} (hp : p.Prime) (exp : ∀ g : G, g ^ p = 1) (h : Nat.card G ≤ p^d) :
    Group.rank G ≤ d := by
  classical
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) (G := Additive G) fun x =>
    show Additive.ofMul (x.toMul ^ p) = Additive.ofMul 1 from congrArg Additive.ofMul (exp _)
  have : Module.Finite (ZMod p) (Additive G) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive G)
  let S := Finset.univ.image (fun i => (b i).toMul)
  have l : Subgroup.closure (S : Set G) = ⊤ := by
    let M := AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup (Subgroup.closure (S : Set G)))
    have le : ⊤ ≤ M := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (b i).toMul ∈ Subgroup.closure (S : Set G)
      exact Subgroup.subset_closure (show (b i).toMul ∈ S from
        Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact top_unique (fun g _ => le (show Additive.ofMul g ∈ (⊤ : Submodule (ZMod p) (Additive G)) from trivial))
  refine le_trans (Group.rank_le l) (le_trans Finset.card_image_le ?_)
  rw [Finset.card_univ,Fintype.card_fin]
  have c := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive G)
  rw [Nat.card_zmod] at c
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (c.symm.le.trans h)

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] End k V)
    {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

namespace TwistedBy

theorem invariant_form (b : V →ₗ[k] V →ₗ[k] k) (nd : ∀ x, x ≠ 0 → ∃ y, b x y ≠ 0)
    (inv : ∀ (a : H) x y, b (ρ a x) y = b x (ρ (antipode k a) y)) :
    letI := hopfAlgebra hJ
    ∃ c : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, c x y ≠ 0) ∧
      ∀ (g : GroupLike k (TwistedBy J)) x y, c (action hJ ρ g x) y =
        c x (action hJ ρ g⁻¹ y) := by
  let := hopfAlgebra hJ
  let t := antipodeUnit hJ
  let c : V →ₗ[k] V →ₗ[k] k := (b.flip.comp (ρ t.val)).flip
  refine ⟨c,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := nd x hx
    refine ⟨ρ t.inv y,?_⟩
    change b x (ρ t.val (ρ t.inv y)) ≠ 0
    rw [← End.mul_apply,← map_mul,t.val_inv,map_one,End.one_apply]
    exact hy
  · intro g x y
    let a : H := g.val
    change b (ρ a x) (ρ t.val y) = b x (ρ t.val (ρ (t.inv * (antipode k a * t.val)) y))
    rw [inv,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,← mul_assoc t.val,
      t.val_inv,one_mul]

end TwistedBy

namespace QuantumGroup
variable {ι : Type*} {D : Datum k ι} (π : U D →ₐc[k] H)

theorem noncentral (surj : Function.Surjective π) (hw : ∀ i, D.w i i ≠ 1)
    {p : ℕ} (odd : Odd p) (powK : ∀ i, π (K D i)^p = 1)
    (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H)) :
    ∃ g : GroupLike k H, ∃ z : End k V, ¬ Commute (ρ g.val) z := by
  by_contra! h
  let f := ρ.comp π.toAlgHom
  have kill (i : ι) (x : U D) (c : k) (ne : c ≠ 1)
      (e : K D i * x = c • (x * K D i)) : f x = 0 := by
    have t := congrArg f e
    rw [map_mul,map_smul,map_mul] at t
    have eq : f (K D i) * f x = f x * f (K D i) := h (toral π i) (f x)
    rw [eq] at t
    have z : f x * f (K D i) = 0 := by
      by_contra nz
      exact ne (smul_left_injective k nz (t.symm.trans (one_smul k _).symm))
    simpa only [mul_assoc,← map_mul,K_mul_Kinv,map_one,mul_one,zero_mul] using
      congrArg (fun y => y * f (Kinv D i)) z
  have he (i : ι) := kill i _ _ (hw i) (K_mul_E D i i)
  have hf (i : ι) := kill i _ _ (inv_ne_one.mpr (hw i)) (K_mul_F D i i)
  have hk (i : ι) : f (K D i) = 1 := by
    have e := congrArg f (commutator D i)
    rw [map_sub,map_mul,map_mul,map_smul,map_sub,he,zero_mul,mul_zero,sub_self] at e
    have t := sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left (D.coeff_ne_zero i))
    have sq : f (K D i)^2 = 1 := by
      rw [pow_two,← map_one f,← K_mul_Kinv D i,map_mul,t]
    have power : f (K D i)^p = 1 := by
      change ρ (π (K D i))^p = 1
      rw [← map_pow,powK,map_one]
    have w := pow_gcd_eq_one.mpr ⟨sq,power⟩
    rwa [(Nat.coprime_two_left.mpr odd).gcd_eq_one,pow_one] at w
  have eq : f = (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (U D)) := by
    apply hom_ext D
    intro a
    change f (gen D a) = algebraMap k _ (counit (R := k) (gen D a))
    rw [counit_gen]
    cases a with
    | E i => rw [epsilon,map_zero]; exact he i
    | F i => rw [epsilon,map_zero]; exact hf i
    | K i => rw [epsilon,map_one]; exact hk i
    | Kinv i =>
      rw [epsilon,map_one]
      change f (Kinv D i) = 1
      rw [← map_one f,← K_mul_Kinv D i,map_mul,hk,one_mul]
  apply nontriv
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := surj y
  change f x = algebraMap k _ (counit (R := k) (π x))
  rw [CoalgHomClass.counit_comp_apply,eq]
  rfl

end QuantumGroup


variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k H]

/-- The two estimates used in Theorem 5.7. The first follows from projective
faithfulness, the second from an invariant form, with no symmetry condition. -/
theorem TwistedBy.rank_bounds {p : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : QuasiExponent.qexp k H ∣ p)
    (simple : ∀ {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L),
      f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H) → Function.Injective f)
    (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    (small : finrank k V < p) :
    letI := hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    ((∃ g : GroupLike k H, ∃ z : End k V, ¬ Commute (ρ g.val) z) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V - 1) ∧
    (∀ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) →
      (∀ (a : H) x y, b (ρ a x) y = b x (ρ (antipode k a) y)) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V / 2) := by
  let := hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  have : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
  obtain ⟨comm,pow⟩ := elementary hJ hp exp simple ρ nontriv small
  constructor
  · intro nc
    have : Nontrivial V := by
      by_contra! s
      apply nontriv
      ext
      exact Subsingleton.elim _ _
    apply SmallDegree.rank_le hp pow
    apply SmallDegree.projective_bound (action hJ ρ) hp.pos pow
    intro g c h
    exact GroupLike.val_injective (projective ρ hJ simple nc (g := g.val)
      g.isGroupLikeElem_val (c := c) (by rw [Algebra.algebraMap_eq_smul_one]; exact h))
  · intro b nd inv
    obtain ⟨c,hc,ic⟩ := invariant_form ρ hJ b nd inv
    apply SmallDegree.rank_le hp pow
    apply SmallDegree.selfdual_bound (action hJ ρ) hp.pos pow c hc ic odd
    intro g h
    exact GroupLike.val_injective (detects hJ simple ρ nontriv (g := g.val)
      g.isGroupLikeElem_val h)

namespace QuantumGroup.Borel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Datum k ι} {π : U D →ₐc[k] H}
    {P N : Type*} [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    [FiniteDimensional k P] [FiniteDimensional k N]

/-- With the defining quantum module, these are the type A bound in dimension
n and the types B, C, D bounds in dimension 2n+1 or 2n, respectively. -/
theorem rank_bounds (pos : Side π true P) (neg : Side π false N)
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    {p : ℕ} (hp : p.Prime) (hq : IsPrimitiveRoot D.q p) (hd : ∀ i, (D.d i).Coprime p)
    (det : p.Coprime D.A.det.natAbs) (odd : Odd p)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^p = 1)
    (nontriv : ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H))
    (small : finrank k V < p) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    letI : Finite (GroupLike k (TwistedBy J)) := finite_groupLike k _
    Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V - 1 ∧
    (∀ b : V →ₗ[k] V →ₗ[k] k, (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) →
      (∀ (a : H) x y, b (ρ a x) y = b x (ρ (antipode k a) y)) →
      Group.rank (GroupLike k (TwistedBy J)) ≤ finrank k V / 2) := by
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hp.one_lt
  have h := TwistedBy.rank_bounds ρ hJ hp odd ((qexp_iff π surj _).mpr powK)
    (fun f t => simple_paired pos neg ep en hq hd det odd hp.one_lt surj fin conn powK f t)
    nontriv small
  exact ⟨h.1 (noncentral ρ π surj hw odd powK nontriv),h.2⟩

end QuantumGroup.Borel

end CatLib
