/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:02:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CupPrimitives

/-! # Nondegeneracy on a punctured sphere

A nonprincipal cocycle produces an extension with no invariant
retraction to the scalar line. Consequently the prescribed residues
can realize a nonzero scalar at the last puncture. Projecting this
lift gives a second cocycle. The cup product cannot have a primitive
vanishing on every peripheral power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B V K : Type} [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V}

/-- Vanishing on the powers of the chosen peripheral elements. -/
def KillsPowers (D : Set B) (r : ℕ) (z : adicCocycles κ α) : Prop :=
  ∀ g ∈ D, eval (g^r) z = 0

namespace InvariantForm

private theorem principal_at (P : InvariantForm α) (z : adicCocycles κ α)
    (f : Module.Dual ℂ (V × ℂ)) (h : f (0,1) = 1) {g : B}
    (e : ∀ x, f (P.extension z g x) = f x) :
    eval g z = α g (P.form.symm (f.comp (inl ℂ V ℂ))) - P.form.symm (f.comp (inl ℂ V ℂ)) := by
  let v := P.form.symm (f.comp (inl ℂ V ℂ))
  have fx (u : V) (a : ℂ) : f (u,a) = P.form v u + a := by
    have q : (u,a) = (u,0) + a • ((0,1) : V × ℂ) := by simp
    rw [q,map_add,map_smul,h,smul_eq_mul,mul_one]
    unfold v
    rw [P.form.apply_symm_apply]
    rfl
  apply P.form.injective
  apply LinearMap.ext
  intro u
  have k := e (α g⁻¹ u,0)
  change f (α g (α g⁻¹ u),0 + P.form (eval g z) (α g (α g⁻¹ u))) = _ at k
  rw [α.self_inv_apply,zero_add,fx,fx,add_zero] at k
  have m := P.invariant g v (α g⁻¹ u)
  rw [α.self_inv_apply] at m
  change P.form (eval g z) u = P.form (α g v - v) u
  rw [map_sub,LinearMap.sub_apply,m,← k,add_sub_cancel_left]

variable {I : Type} [Finite I] {p ℓ r : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
  (S : SpherePresentation I B p) [T2Space B] [FiniteDimensional ℂ V]
  (P : InvariantForm α)

include S in
theorem scalar_residue (hp : ℓ.Coprime p) (c : PlaceContinuous ι.toRingHom α)
    (triv : ∀ x ∈ S.punctures, α (x ^ r) = 1)
    (z : adicCocycles ι.toRingHom α) (loc : KillsPowers S.punctures r z)
    (ne : mkClass ι.toRingHom α z ≠ 0) :
    (0,1) ∈ S.residues ι.toRingHom (P.extension z) r := by
  by_contra d
  obtain ⟨f,hf,h⟩ := LinearMap.exists_extend_of_notMem
    (0 : S.residues ι.toRingHom (P.extension z) r →ₗ[ℂ] ℂ) d 1
  have kill : ∀ x ∈ S.residues ι.toRingHom (P.extension z) r, f x = 0 :=
    fun x m => DFunLike.congr_fun hf ⟨x,m⟩
  have t (i) : P.extension z (S.gen i ^ r) = 1 := by
    have m : S.gen i ∈ S.punctures := Set.mem_insert_of_mem _ (Set.mem_range_self _)
    exact P.extension_trivial z (triv _ m) (loc _ m)
  apply ne
  apply (exact_class c _).mpr
  refine ⟨P.form.symm (f.comp (inl ℂ V ℂ)),S.ext fun i => ?_⟩
  exact (P.principal_at z f h (S.invariant_of_annihilates hp
    (P.continuous_extension z c) t kill i)).symm

include S P in
theorem nondegenerate (hp : ℓ.Coprime p) (hr : 0 < r) (c : PlaceContinuous ι.toRingHom α)
    (triv : ∀ x ∈ S.punctures, α (x ^ r) = 1)
    (z : adicCocycles ι.toRingHom α) (loc : KillsPowers S.punctures r z)
    (ne : mkClass ι.toRingHom α z ≠ 0) :
    ∃ w : adicCocycles ι.toRingHom α, KillsPowers S.punctures r w ∧
      ∀ b, P.Primitive z w b → (∀ x ∈ S.punctures, b (x^r) = 0) → False := by
  obtain ⟨y,u,v⟩ := P.scalar_residue S hp c triv z loc ne
  have m : eval S.last (P.project y) = 0 := congrArg Prod.fst v
  refine ⟨P.project y,?_,?_⟩
  · rintro x (rfl | ⟨i,rfl⟩)
    · exact (agree_pow (w := 0) (m.trans (map_zero _).symm) r).trans (map_zero _)
    exact congrArg Prod.fst (u i)
  intro b h e
  have a := h.last_value (P.primitive y) (g := S.gen) S.word hr (fun i =>
    (e _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))).trans
      (congrArg Prod.snd (u i)).symm)
  have l : b S.last = 1 := a.trans (congrArg Prod.snd v)
  have k := h.pow_right m r
  rw [e _ (Set.mem_insert _ _),l,mul_one] at k
  exact (Nat.cast_ne_zero.mpr hr.ne') k.symm

end InvariantForm

end CatLib.Frobenius.External.Companion
