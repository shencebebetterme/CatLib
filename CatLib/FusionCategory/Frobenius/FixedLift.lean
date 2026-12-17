/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:00:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks

/-! # Fixed vectors modulo a subrepresentation

The fixed-point lifting property descends across finite covers and
transports along equivariant linear equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {G H J V W : Type*} [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]


def FixedLift (ρ : Representation ℂ G V) : Prop :=
  ∀ (K : Subrepresentation ρ) (x : V), (∀ g, ρ g x - x ∈ K) →
    ∃ y, y - x ∈ K ∧ ∀ g, ρ g y = y

theorem fixedLift_of_semisimple {ρ : Representation ℂ G V}
    (ss : ρ.IsSemisimpleRepresentation) : FixedLift ρ := by
  intro K x hx
  obtain ⟨p,hp,he⟩ := split ss K
  refine ⟨x - (p x : V),?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub]
    exact K.toSubmodule.neg_mem (p x).property
  · intro g
    have h : p (ρ g x - x) = ⟨ρ g x - x,hx g⟩ := hp ⟨_,hx g⟩
    rw [map_sub,he] at h
    have eq : ρ g (p x) - (p x : V) = ρ g x - x := congrArg Subtype.val h
    rw [map_sub]
    rw [← sub_eq_zero]
    calc
      _ = (ρ g x - x) - (ρ g (p x) - (p x : V)) := by abel
      _ = 0 := sub_eq_zero.mpr eq.symm

theorem FixedLift.transport {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
    (h : FixedLift σ) (e : V ≃ₗ[ℂ] W) (f : G →* H) (surj : Function.Surjective f)
    (he : ∀ g v, e (ρ g v) = σ (f g) (e v)) : FixedLift ρ := by
  intro K x hx
  let L : Subrepresentation σ := {
    toSubmodule := K.toSubmodule.map e.toLinearMap
    apply_mem_toSubmodule := by
      rintro a _ ⟨v,hv,rfl⟩
      obtain ⟨g,rfl⟩ := surj a
      exact ⟨ρ g v,K.apply_mem_toSubmodule _ hv,he _ _⟩ }
  obtain ⟨y,⟨z,hz,heq⟩,hy⟩ := h L (e x) fun a => by
    obtain ⟨g,rfl⟩ := surj a
    exact ⟨ρ g x - x,hx _,(map_sub e _ _).trans (by rw [he])⟩
  refine ⟨e.symm y,?_,?_⟩
  · have eq : z = e.symm y - x := e.injective (by rw [map_sub,e.apply_symm_apply]; exact heq)
    exact eq ▸ hz
  · intro g
    apply e.injective
    rw [he,e.apply_symm_apply,hy]

theorem FixedLift.average {ρ : Representation ℂ G V} [Finite H] (q : G →* H)
    (hq : Function.Surjective q) (K : Subrepresentation ρ) (x : V)
    (hx : ∀ g, ρ g x - x ∈ K) (fixed : ∀ g, q g = 1 → ρ g x = x) :
    ∃ y, y - x ∈ K ∧ ∀ g, ρ g y = y := by
  let := Fintype.ofFinite H
  have same (g h : G) (e : q g = q h) : ρ g x = ρ h x := by
    have hd := fixed (h⁻¹ * g) (by rw [map_mul,map_inv,e,inv_mul_cancel])
    calc
      _ = ρ (h * (h⁻¹ * g)) x := by rw [mul_inv_cancel_left]
      _ = ρ h x := by rw [map_mul,End.mul_apply,hd]
  choose s hs using hq
  let t := ∑ i : H, ρ (s i) x
  let N : ℂ := Fintype.card H
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨N⁻¹ • t,?_,?_⟩
  · have h : t - N • x ∈ K.toSubmodule := by
      have hh := K.toSubmodule.sum_mem (t := Finset.univ) (fun (i : H) _ => hx (s i))
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ] at hh
      exact hh
    change _ ∈ K.toSubmodule
    simpa only [smul_sub,inv_smul_smul₀ hn] using K.toSubmodule.smul_mem (N⁻¹) h
  · intro g
    have h (i : H) : ρ g (ρ (s i) x) = ρ (s (q g * i)) x := by
      rw [← End.mul_apply,← map_mul]
      exact same _ _ (by rw [map_mul,hs,hs])
    rw [map_smul]
    unfold t
    simp only [map_sum,h]
    rw [show (∑ i : H, ρ (s (q g * i)) x) = ∑ i : H, ρ (s i) x from
      Equiv.sum_comp (Equiv.mulLeft (q g)) (fun i => ρ (s i) x)]

theorem FixedLift.finite_cover {ρ : Representation ℂ G V} [Finite H] (q : G →* H)
    (f : J →* G) (cover : q.ker ≤ f.range) (h : FixedLift (ρ.comp f)) : FixedLift ρ := by
  intro K x hx
  let L : Subrepresentation (ρ.comp f) :=
    ⟨K.toSubmodule,fun j => K.apply_mem_toSubmodule (f j)⟩
  obtain ⟨z,hz,hf⟩ := h L x (fun j => hx (f j))
  have shift (g : G) : ρ g z - z ∈ K := by
    have hs := K.apply_mem_toSubmodule g (show z - x ∈ K.toSubmodule from hz)
    have ht := K.toSubmodule.sub_mem (K.toSubmodule.add_mem hs (hx g)) hz
    rw [map_sub,sub_add_sub_cancel,sub_sub_sub_cancel_right] at ht
    exact ht
  obtain ⟨y,hy,hg⟩ := FixedLift.average q.rangeRestrict q.rangeRestrict_surjective K z shift
    (fun g hg => by
      obtain ⟨j,rfl⟩ := cover (MonoidHom.mem_ker.mpr (congrArg Subtype.val hg))
      exact hf j)
  exact ⟨y,by change _ ∈ K.toSubmodule; simpa using K.toSubmodule.add_mem hy hz,hg⟩

/-- The space of possible changes in a retraction onto an invariant
subspace, inside the conjugation representation. -/
def changes {ρ : Representation ℂ G V} (U : Subrepresentation ρ) :
    Subrepresentation (ρ.linHom ρ) where
  toSubmodule := {
    carrier := {z | (∀ v, z v ∈ U) ∧ (∀ u ∈ U, z u = 0)}
    zero_mem' := ⟨fun _ => U.toSubmodule.zero_mem,fun _ _ => rfl⟩
    add_mem' := by
      rintro z w ⟨hz,ha⟩ ⟨hw,hb⟩
      exact ⟨fun v => U.toSubmodule.add_mem (hz v) (hw v),
        fun u hu => by rw [LinearMap.add_apply,ha _ hu,hb _ hu,add_zero]⟩
    smul_mem' := by
      rintro c z ⟨hz,ha⟩
      exact ⟨fun v => U.toSubmodule.smul_mem c (hz v),
        fun u hu => by rw [LinearMap.smul_apply,ha _ hu,smul_zero]⟩ }
  apply_mem_toSubmodule := by
    rintro g z ⟨hz,ha⟩
    refine ⟨fun v => U.apply_mem_toSubmodule g (hz (ρ g⁻¹ v)),?_⟩
    intro u hu
    change ρ g (z (ρ g⁻¹ u)) = 0
    rw [ha _ (U.apply_mem_toSubmodule _ hu),map_zero]

/-- An equivariant retraction supplies a complementary subrepresentation. -/
theorem complement_of_retraction {ρ : Representation ℂ G V} (U : Subrepresentation ρ)
    (y : Module.End ℂ V) (mem : ∀ v, y v ∈ U)
    (ret : ∀ u : U.toSubmodule, y u = u.val)
    (fixed : ∀ g, ρ.linHom ρ g y = y) :
    ∃ K : Subrepresentation ρ, IsCompl U K := by
  let q := y.codRestrict U.toSubmodule mem
  have split : ∀ u : U.toSubmodule, q u = u := fun u => Subtype.ext (ret u)
  let K : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker q
    apply_mem_toSubmodule := by
      intro g v hv
      have hz : y v = 0 := congrArg Subtype.val (show q v = 0 from hv)
      change q (ρ g v) = 0
      apply Subtype.ext
      change y (ρ g v) = 0
      have e : ρ g (y (ρ g⁻¹ (ρ g v))) = y (ρ g v) := DFunLike.congr_fun (fixed g) (ρ g v)
      rw [← e,← End.mul_apply (ρ g⁻¹) (ρ g),← map_mul,inv_mul_cancel,map_one,End.one_apply,hz,map_zero] }
  have hc := LinearMap.isCompl_of_proj (f := q) split
  exact ⟨K,disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

/-- Lifting a fixed class in the conjugation representation turns any
linear retraction onto an invariant subspace into an equivariant one. -/
theorem semisimple_of_adjoint {ρ : Representation ℂ G V}
    (h : FixedLift (ρ.linHom ρ)) : ρ.IsSemisimpleRepresentation := by
  constructor
  intro U
  obtain ⟨A,hA⟩ := exists_isCompl U.toSubmodule
  let p := U.toSubmodule.projectionOnto A hA
  let x := U.toSubmodule.subtype ∘ₗ p
  have h₁ (v : V) : x v ∈ U := (p v).property
  have h₂ (u : V) (hu : u ∈ U) : x u = u :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hA ⟨u,hu⟩)
  have shift (g : G) : ρ.linHom ρ g x - x ∈ changes U := by
    refine ⟨fun v => U.toSubmodule.sub_mem
      (U.apply_mem_toSubmodule g (h₁ (ρ g⁻¹ v))) (h₁ v),?_⟩
    intro u hu
    change ρ g (x (ρ g⁻¹ u)) - x u = 0
    rw [h₂ _ hu,h₂ _ (U.apply_mem_toSubmodule _ hu),← End.mul_apply,
      ← map_mul,mul_inv_cancel,map_one,End.one_apply,sub_self]
  obtain ⟨y,⟨hy,hy'⟩,fixed⟩ := h (changes U) x shift
  have mem (v : V) : y v ∈ U := by
    have hh : y v - x v ∈ U := hy v
    have := U.toSubmodule.add_mem hh (h₁ v)
    rwa [sub_add_cancel] at this
  have ret (u : U.toSubmodule) : y u = u.val :=
    (sub_eq_zero.mp (show y u - x u = 0 from hy' u u.property)).trans (h₂ _ u.property)
  exact complement_of_retraction U y mem ret fixed

end CatLib.Frobenius.Constituent
