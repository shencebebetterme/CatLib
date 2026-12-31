/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:56:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidReturn

/-! # Assembling periodic comparisons from individual summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

/-- An intertwiner which maps enough of a subspace onto that subspace.
It may have a kernel on the ambient space. -/
def CoversAt (α : completion G →ₜ* completion G) (U : Subrepresentation R) (k : ℕ) : Prop :=
  ∃ L : End ℂ V, (∀ g, L * R g = R (α^[k] g) * L) ∧
    ∀ y ∈ U, ∃ x ∈ U, L x = y

def CoversAfter (α : completion G →ₜ* completion G) (U : Subrepresentation R) : Prop :=
  ∃ k : ℕ, 0 < k ∧ CoversAt α U k

variable {U W K : Subrepresentation R}

theorem CoversAt.multiple (h : CoversAt α U k) (m : ℕ) : CoversAt α U (k*m) := by
  obtain ⟨L,e,s⟩ := h
  refine ⟨L^m,fun g => ?_,?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,e,mul_assoc,Nat.mul_succ,add_comm,iterate_add_apply]
  induction m with
  | zero => exact fun y u => ⟨y,u,by rw [pow_zero,End.one_apply]⟩
  | succ m ih =>
    intro y u
    obtain ⟨z,a,rfl⟩ := s y u
    obtain ⟨x,b,rfl⟩ := ih z a
    exact ⟨x,b,by rw [pow_succ',End.mul_apply]⟩

theorem CoversAfter.combine (P : End ℂ V) (m : ∀ g, P * R g = R g * P)
    (a : ∀ x ∈ U, P x ∈ W) (b : ∀ x ∈ U, x - P x ∈ K)
    (i : ∀ x ∈ W, P x = x) (j : ∀ x ∈ K, P x = 0) (wu : W ≤ U) (ku : K ≤ U)
    (h : CoversAfter α W) (t : CoversAfter α K) : CoversAfter α U := by
  obtain ⟨l,p,v⟩ := h
  obtain ⟨k,q,w⟩ := t
  obtain ⟨L,e,s⟩ := v.multiple k
  have y := w.multiple l
  rw [Nat.mul_comm k] at y
  obtain ⟨T,d,o⟩ := y
  refine ⟨l*k,Nat.mul_pos p q,L*P + T*(1-P),fun g => ?_,fun z hz => ?_⟩
  · have n : (1-P) * R g = R g * (1-P) := by rw [sub_mul,one_mul,m,mul_sub,mul_one]
    rw [add_mul,mul_assoc,m,mul_assoc T,n,← mul_assoc L,e,← mul_assoc T,d,
      mul_add,mul_assoc,mul_assoc]
  obtain ⟨x,hx,u⟩ := s (P z) (a z hz)
  obtain ⟨y,hy,v⟩ := o (z - P z) (b z hz)
  refine ⟨x+y,U.toSubmodule.add_mem (wu hx) (ku hy),?_⟩
  rw [LinearMap.add_apply,End.mul_apply,End.mul_apply,LinearMap.sub_apply,
    End.one_apply,map_add P,i x hx,j y hy,add_zero,add_sub_cancel_left,u,v,add_sub_cancel]

theorem returns_of_atoms [FiniteDimensional ℂ V] (s : R.IsSemisimpleRepresentation)
    (h : ∀ U : Subrepresentation R, IsAtom U → CoversAfter α U) : Returns α R := by
  suffices ∀ U : Subrepresentation R, CoversAfter α U by
    obtain ⟨k,p,L,e,i⟩ := this ⊤
    have t : Surjective L := fun y =>
      let ⟨x,_,u⟩ := i y Submodule.mem_top
      ⟨x,u⟩
    exact ⟨k,p,L,(End.isUnit_iff _).mpr ⟨LinearMap.injective_iff_surjective.mpr t,t⟩,e⟩
  intro U
  induction d : finrank ℂ U.toSubmodule using Nat.strong_induction_on generalizing U with
  | h d ih =>
    by_cases bot : U = ⊥
    · refine ⟨1,Nat.one_pos,0,fun g => by rw [mul_zero,zero_mul],fun y u => ⟨y,u,?_⟩⟩
      rw [bot] at u
      exact ((Submodule.mem_bot ℂ).mp u).symm
    by_cases atom : IsAtom U
    · exact h U atom
    obtain ⟨W,lt,nz⟩ : ∃ W < U, W ≠ ⊥ := by
      by_contra! no
      exact atom ⟨bot,no⟩
    obtain ⟨p,i,hp⟩ := Constituent.split s W
    let K : Subrepresentation R := {
      toSubmodule := LinearMap.ker p
      apply_mem_toSubmodule := fun g {x} hx => by
        change p (R g x) = 0
        rw [hp,show p x = 0 from hx,map_zero] }
    have lt' : U ⊓ K < U := by
      apply lt_of_le_of_ne inf_le_left
      intro eq
      apply nz
      apply bot_unique
      intro x hx
      have q : p x = 0 := (inf_eq_left.mp eq) (lt.le hx)
      exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((i ⟨x,hx⟩).symm.trans q))
    let P := W.toSubmodule.subtype.comp p
    have descend (T : Subrepresentation R) (a : T < U) :=
      ih _ ((Submodule.finrank_lt_finrank_of_lt
        (show T.toSubmodule < U.toSubmodule from a)).trans_eq d) T rfl
    refine CoversAfter.combine (W := W) (K := U ⊓ K) P (fun g => LinearMap.ext fun x => congrArg Subtype.val (hp g x))
      (fun x _ => (p x).property) ?_ (fun x a => congrArg Subtype.val (i ⟨x,a⟩))
      (fun x a => congrArg (W.toSubmodule.subtype) (show p x = 0 from a.2) |>.trans (map_zero _))
      lt.le inf_le_left (descend W lt) (descend _ lt')
    intro x a
    refine ⟨U.toSubmodule.sub_mem a (lt.le (p x).property),?_⟩
    change p (x - (p x : V)) = 0
    rw [map_sub,i,sub_self]

end Association

end CatLib.Frobenius.Growth
