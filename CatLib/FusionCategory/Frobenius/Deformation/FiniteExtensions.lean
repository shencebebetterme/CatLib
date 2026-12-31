/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:36:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Coefficients
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Extensions of finite images in positive characteristic

Restrict to the common kernel of a subrepresentation and its quotient.
There the off-diagonal block is additive, and finite generation suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]

theorem finite_units (t : (range ρ).Finite) : Finite ρ.toHomUnits.range := by
  have := t.to_subtype
  refine Finite.of_injective (fun g : ρ.toHomUnits.range =>
    (⟨g.val.val,?_⟩ : range ρ)) (fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e)))
  obtain ⟨a,h⟩ := g.property
  exact ⟨a,congrArg Units.val h⟩

variable [Group.FG H]

include ℓ in
theorem finite_translations (f : H →* Multiplicative (End K V)) :
    (range f).Finite := by
  have := Group.fg_of_surjective f.rangeRestrict_surjective
  have : IsMulTorsion f.range := by
    intro x
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ,(Fact.out : ℓ.Prime).pos,Subtype.ext ?_⟩
    change ℓ • x.val.toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero,zero_smul]
  exact Set.finite_coe_iff.mp (CommGroup.finite_of_fg_isMulTorsion f.range this)

include ℓ in
theorem finite_extension (S : Subrepresentation ρ)
    (a : (range (S.toRepresentation.comp j)).Finite)
    (b : (range (S.quotient.comp j)).Finite) : (range (ρ.comp j)).Finite := by
  let p := S.toRepresentation.comp j
  let w := S.quotient.comp j
  let q := p.toHomUnits.rangeRestrict.prod w.toHomUnits.rangeRestrict
  have := finite_units a
  have := finite_units b
  have := Subgroup.finiteIndex_ker q
  let A := ρ.comp j
  have u (g : q.ker) : p g.val = 1 ∧ w g.val = 1 := by
    have t : (p.toHomUnits.rangeRestrict g.val,w.toHomUnits.rangeRestrict g.val) = 1 :=
      g.property
    exact ⟨congrArg (fun y => y.fst.val.val) t,congrArg (fun y => y.snd.val.val) t⟩
  have v (g h : q.ker) (x : V) : A g.val (A h.val x - x) = A h.val x - x := by
    have rangeS : A h.val x - x ∈ S.toSubmodule := by
      rw [← Submodule.Quotient.eq]
      exact (S.quotient_apply_mk (j h.val) x).symm.trans
        (LinearMap.congr_fun (u h).2 _)
    exact congrArg Subtype.val (LinearMap.congr_fun (u g).1 ⟨_,rangeS⟩)
  let t : q.ker →* Multiplicative (End K V) := {
    toFun g := Multiplicative.ofAdd (A g.val - 1)
    map_one' := by change A 1 - 1 = 0; rw [map_one,sub_self]
    map_mul' g h := by
      change A (g.val*h.val) - 1 = A g.val - 1 + (A h.val - 1)
      ext x
      rw [map_mul,LinearMap.sub_apply,End.mul_apply,End.one_apply,
        LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sub_apply,End.one_apply]
      have r := v g h x
      rw [map_sub] at r
      exact (sub_add_sub_cancel (A g.val (A h.val x)) (A g.val x) x).symm.trans
        (by rw [r,add_comm]) }
  choose C e using fun y : q.range => y.property
  have z : (range (A ∘ C)).Finite := finite_range _
  refine (z.image2 (fun m y => m * (Multiplicative.toAdd y + 1)) (finite_translations (ℓ := ℓ) t)).subset ?_
  rintro _ ⟨g,rfl⟩
  let y : q.range := ⟨q g,g,rfl⟩
  have k : (C y)⁻¹ * g ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e]
    exact inv_mul_cancel _
  refine ⟨_,mem_range_self y,_,mem_range_self (⟨_,k⟩ : q.ker),?_⟩
  change A (C y) * (A ((C y)⁻¹ * g) - 1 + 1) = A g
  rw [sub_add_cancel,← map_mul,mul_inv_cancel_left]


include ℓ in
/-- To test finiteness on a finitely generated group it suffices to test
the simple subquotients, even if the original representation does not split. -/
theorem Coefficients.finite [FiniteDimensional K V] (c : Coefficients L ρ)
    (test : ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (π : Representation K G W), Coefficients L π → π.IsIrreducible →
        (range (π.comp j)).Finite) :
    (range (ρ.comp j)).Finite := by
  induction hd : finrank K V using Nat.strong_induction_on generalizing V with
  | h d ih =>
    cases subsingleton_or_nontrivial V with
    | inl =>
      exact (finite_singleton (1 : End K V)).subset
        (range_subset_iff.mpr fun _ => Subsingleton.elim _ _)
    | inr =>
      by_cases i : ρ.IsIrreducible
      · exact test V ρ c i
      obtain ⟨S,b,t⟩ : ∃ S : Subrepresentation ρ, S.toSubmodule ≠ ⊥ ∧ S.toSubmodule ≠ ⊤ := by
        by_contra! r
        have : Nontrivial (Subrepresentation ρ) :=
          ⟨⊥,⊤,fun e => bot_ne_top (α := Submodule K V) (Subrepresentation.ext_iff.mp e)⟩
        exact i ⟨fun S => (eq_or_ne S.toSubmodule ⊥).elim
          (fun e => Or.inl (Subrepresentation.ext e)) (fun a => Or.inr (Subrepresentation.ext (r S a)))⟩
      have := Submodule.nontrivial_iff_ne_bot.mpr b
      have m := Module.finrank_pos (R := K) (M := S.toSubmodule)
      have k := S.toSubmodule.finrank_quotient_add_finrank
      exact finite_extension (ℓ := ℓ) S
        (ih _ ((Submodule.finrank_lt t).trans_eq hd) (c.sub S) rfl)
        (ih (finrank K (V ⧸ S.toSubmodule)) (by omega) (c.quotient S) rfl)
end CatLib.Frobenius.Deformation
