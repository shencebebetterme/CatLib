/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:39:27 +08:00
-/
module

public import CatLib.LieTheory.CasimirOperator
public import Mathlib.LinearAlgebra.Projection

/-! # Weyl complete reducibility in characteristic zero

A fixed vector lifts across a trivial quotient. Indeed, a sufficiently
high Casimir power splits off a proper invariant kernel mapping onto that
quotient. Induct on the dimension, then apply the lifting result to the
restriction from linear maps to their values on an invariant subspace.
-/

@[expose] public section
namespace CatLib.LieTheory
open LieModule LieAlgebra
open Module Filter
variable (k L M : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [IsSemisimple k L]
    [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] [FiniteDimensional k M]

/-- Every vector in the image of a trivial quotient has an invariant lift. -/
theorem exists_invariant_lift {W : Type*} [AddCommGroup W] [Module k W] (f : M →ₗ[k] W)
    (hf : ∀ x : L, ∀ m : M, f ⁅x,m⁆ = 0) (v : M) :
    ∃ w : M, f w = f v ∧ ∀ x : L, ⁅x,w⁆ = 0 := by
  induction h : finrank k M using Nat.strong_induction_on generalizing M with
  | h dim ih =>
    by_cases triv : ∀ x : L, ∀ m : M, ⁅x,m⁆ = 0
    · exact ⟨v,rfl,fun x => triv x v⟩
    obtain ⟨C,hC,hfC,hn⟩ := exists_equivariant_of_nontrivial_action k L M triv f hf
    obtain ⟨n,hsplit⟩ := (eventually_atTop.1 C.eventually_codisjoint_ker_pow_range_pow)
    have split := (hsplit (n+1) (Nat.le_succ n)).eq_top
    let T := C ^ (n+1)
    let N : LieSubmodule k L M :=
      { toSubmodule := LinearMap.ker T
        lie_mem := by
          intro x m hm
          change T m = 0 at hm
          change T ((toEnd k L M x) m) = 0
          have eq := LinearMap.congr_fun ((hC x).pow_right (n+1)).eq m
          change toEnd k L M x (T m) = T (toEnd k L M x m) at eq
          rw [← eq, hm, map_zero] }
    have lt : finrank k N < dim := by
      have hne : LinearMap.ker T ≠ ⊤ := fun eq =>
        hn ⟨n+1,LinearMap.ker_eq_top.mp eq⟩
      have aux := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      rw [finrank_top, h] at aux
      exact aux
    obtain ⟨a,ha,_,⟨m,rfl⟩,eq⟩ := Submodule.mem_sup.mp
      (show v ∈ LinearMap.ker T ⊔ LinearMap.range T from split.symm ▸ Submodule.mem_top)
    have fa : f a = f v := by
      rw [← eq,map_add,show T = C * C ^ n from pow_succ' C n,Module.End.mul_apply,hfC,add_zero]
    obtain ⟨w,hw,hw'⟩ := ih _ lt N (f.comp N.toSubmodule.subtype) (fun x u => hf x u) ⟨a,ha⟩ rfl
    exact ⟨w,hw.trans fa,fun x => congrArg Subtype.val (hw' x)⟩

/-- Equivariantly retract a finite-dimensional module onto any invariant subspace. -/
theorem exists_equivariant_retraction (U : LieSubmodule k L M) :
    ∃ r : M →ₗ[k] U, (∀ u : U, r u = u) ∧ ∀ (x : L) (m : M), r ⁅x,m⁆ = ⁅x,r m⁆ := by
  let N : LieSubmodule k L (M →ₗ[k] U) :=
    { carrier := {r | ∀ x : L, ∀ u : U, ⁅x,r⁆ (u : M) = 0}
      zero_mem' := by intro x u; simp
      add_mem' := by
        intro f g hf hg x u
        rw [lie_add, LinearMap.add_apply,hf,hg,add_zero]
      smul_mem' := by
        intro a f hf x u
        rw [lie_smul, LinearMap.smul_apply,hf,smul_zero]
      lie_mem := by
        intro x f hf y u
        rw [LieHom.lie_apply, hf, lie_zero]
        exact sub_eq_zero.mpr (hf x ⁅y,u⁆).symm }
  let restrict : N →ₗ[k] (U →ₗ[k] U) :=
    { toFun := fun f => f.val.comp U.toSubmodule.subtype
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz (x : L) (f : N) : restrict ⁅x,f⁆ = 0 := LinearMap.ext fun u => f.property x u
  obtain ⟨r,hr⟩ := U.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.toSubmodule.subtype_injective)
  change M →ₗ[k] U at r
  have id (u : U) : r u = u := LinearMap.congr_fun hr u
  have mem : r ∈ N := by
    intro x u
    rw [LieHom.lie_apply,id,sub_eq_zero]
    exact (id ⁅x,u⁆).symm
  obtain ⟨s,hs,hs'⟩ := exists_invariant_lift k L N restrict hz ⟨r,mem⟩
  refine ⟨s,fun u => (LinearMap.congr_fun hs u).trans (id u),fun x m => ?_⟩
  have eq : ⁅x,s.val⁆ = 0 := congrArg Subtype.val (hs' x)
  exact (sub_eq_zero.mp (LinearMap.congr_fun eq m)).symm

/-- Weyl's theorem over an arbitrary field of characteristic zero. -/
theorem weyl_complete_reducibility : ComplementedLattice (LieSubmodule k L M) := by
  constructor
  intro U
  obtain ⟨r,hr,comm⟩ := exists_equivariant_retraction k L M U
  let K : LieSubmodule k L M :=
    { toSubmodule := LinearMap.ker r
      lie_mem := by
        intro x m hm
        change r m = 0 at hm
        change r ⁅x,m⁆ = 0
        rw [comm,hm,lie_zero] }
  exact ⟨K,LieSubmodule.isCompl_toSubmodule.mp (LinearMap.isCompl_of_proj (p := U.toSubmodule) hr)⟩

/-- Whitehead's first lemma. For a semisimple Lie algebra `L` in characteristic zero and
finite-dimensional coefficients `M`, every cocycle `f : L →ₗ[k] M` is of the form
`f x = ⁅x, v⁆` for a single `v : M`. -/
theorem firstWhiteheadLemma : FirstCohomologyVanishes k L M := by
  intro f hf
  have cocycle (x y : L) : f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆ :=
    (sub_eq_zero.mp (DFunLike.congr_fun (DFunLike.congr_fun hf x) y)).symm
  -- On the extension, x acts by (a,v) ↦ (0,[x,v] + a f(x)).
  let : LieRingModule L (k × M) :=
    { bracket := fun x p ↦ (0, ⁅x, p.2⁆ + p.1 • f x)
      add_lie := by intros; ext <;> simp [add_lie, smul_add]; abel
      lie_add := by intros; ext <;> simp [lie_add, add_smul]; abel
      leibniz_lie := by
        intro x y p
        apply Prod.ext
        · simp
        · change ⁅x, ⁅y, p.2⁆ + p.1 • f y⁆ + (0 : k) • f x =
              (⁅⁅x, y⁆, p.2⁆ + p.1 • f ⁅x, y⁆) + (⁅y, ⁅x, p.2⁆ + p.1 • f x⁆ + (0 : k) • f y)
          simp only [lie_add, lie_smul, zero_smul, add_zero, leibniz_lie x y p.2,
            cocycle, smul_sub]
          abel }
  let : LieModule k L (k × M) :=
    { smul_lie := by
        intro a x p
        apply Prod.ext
        · exact (mul_zero a).symm
        · change ⁅a • x, p.2⁆ + p.1 • f (a • x) = a • (⁅x, p.2⁆ + p.1 • f x)
          simp [smul_lie, smul_add, smul_comm a p.1]
      lie_smul := by
        intro a x p
        apply Prod.ext
        · exact (mul_zero a).symm
        · change ⁅x, a • p.2⁆ + (a * p.1) • f x = a • (⁅x, p.2⁆ + p.1 • f x)
          simp [lie_smul, smul_add, mul_smul] }
  obtain ⟨⟨a, m⟩, ha, hm⟩ := exists_invariant_lift k L (k × M) (LinearMap.fst k k M)
    (fun _ _ ↦ rfl) (1, 0)
  change a = 1 at ha
  subst a
  refine ⟨-m, fun x ↦ ?_⟩
  have heq := congrArg Prod.snd (hm x)
  change ⁅x, m⁆ + (1 : k) • f x = 0 at heq
  rw [one_smul] at heq
  rw [lie_neg]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans heq)

end CatLib.LieTheory
