/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:47:32 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Trace
public import CatLib.FusionCategory.Frobenius.TracePairing

/-! # Trace-preserving equivalences of the endomorphism algebras -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory
variable {p : Parameters} {σ : Shape}

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X' Y' Z' : D} [Simple X] [Simple X'] {s : Skein p X σ} {t : Skein p X' σ}
open Skein
open TensorLink
variable {n : ℕ}

def Skein.Spans (s : Skein p X σ) : Prop :=
  ∀ R : ∀ n, (tower X n ⟶ tower X n) → Prop,
    (∀ n, Closed (R n)) →
    (∀ n f, R n f → R (n+1) (f ▷ X)) →
    (∀ n, R (n+2) (g X (tower X n))) →
    (∀ n, R (n+2) (s.e (tower X n))) →
    ∀ n f, R n f

theorem Skein.contract_eq [ExactPairing X X] (s : Skein p X)
    (m : Module.finrank ℂ (𝟙_ C ⟶ X ⊗ X) = 1) (Y : C) :
    ∃ c : ℂ, contract X Y = c • s.e Y := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have ni : s.unit.i ≠ 0 := fun z => id_nonzero _ (by rw [← s.unit.retract,z,zero_comp])
  have nr : s.unit.r ≠ 0 := fun z => id_nonzero _ (by rw [← s.unit.retract,z,comp_zero])
  obtain ⟨c,u⟩ := (finrank_eq_one_iff_of_nonzero' _ ni).mp m (η_ X X)
  rw [simple_hom_finrank_swap] at m
  obtain ⟨b,v⟩ := (finrank_eq_one_iff_of_nonzero' _ nr).mp m (ε_ X X)
  refine ⟨b*c,?_⟩
  change last Y (ε_ X X ≫ η_ X X) = _
  rw [← u,← v,Linear.smul_comp,Linear.comp_smul,smul_smul,last_smul]
  rfl

namespace Both
variable {f h : tower X n ⟶ tower X n} {f' h' : tower X' n ⟶ tower X' n}

theorem symm (v : Both s t n f f') : Both t s n f' f := by
  induction n with
  | zero => obtain ⟨c,e,d⟩ := v; exact ⟨c,d,e⟩
  | succ n ih =>
    cases n with
    | zero => obtain ⟨c,e,d⟩ := v; exact ⟨c,d,e⟩
    | succ n =>
      rw [Both] at v ⊢
      induction v with
      | up u => exact .up (ih u)
      | over u w => exact .over (ih u) (ih w)
      | cut u w => exact .cut (ih u) (ih w)
      | add _ _ a b => exact .add a b
      | smul c _ a => exact .smul c a

theorem total (a : s.Spans) (t : Skein p X' σ) (n : ℕ) (f : tower X n ⟶ tower X n) :
    ∃ f', Both s t n f f' := by
  refine a (fun i g => ∃ g', Both s t i g g') ?_ ?_ ?_ ?_ n f
  · intro i
    have j := joint s t i
    exact ⟨⟨_,j.id⟩,fun ⟨_,u⟩ ⟨_,w⟩ => ⟨_,j.comp u w⟩,fun ⟨_,u⟩ ⟨_,w⟩ => ⟨_,j.add u w⟩,
      fun c _ ⟨_,u⟩ => ⟨_,j.smul c u⟩⟩
  · exact fun i _ ⟨_,u⟩ => ⟨_,u.up⟩
  · exact fun i => ⟨_,cross s t i⟩
  exact fun i => ⟨_,proj s t i⟩

theorem unique (a : t.Spans) (v : Both s t n f f') (w : Both s t n f h') : f' = h' := by
  apply (Frobenius.tracePairingEquiv ℂ t.ribbon.toBraidingTwist.toPivotal (tower X' n)).injective
  ext z
  obtain ⟨y,e⟩ := total a s n z
  exact (traces ((joint s t n).comp e.symm v)).symm.trans (traces ((joint s t n).comp e.symm w))

variable (a : s.Spans) (b : t.Spans)

def equiv (a : s.Spans) (b : t.Spans) (n : ℕ) :
    (tower X n ⟶ tower X n) ≃ₗ[ℂ] (tower X' n ⟶ tower X' n) where
  toFun f := (total a t n f).choose
  invFun f := (total b s n f).choose
  left_inv f := unique a (total b s n _).choose_spec (total a t n f).choose_spec.symm
  right_inv f := unique b (total a t n _).choose_spec (total b s n f).choose_spec.symm
  map_add' f h := unique b (total a t n _).choose_spec
    ((joint s t n).add (total a t n f).choose_spec (total a t n h).choose_spec)
  map_smul' c f := unique b (total a t n _).choose_spec ((joint s t n).smul c
    (total a t n f).choose_spec)

theorem graph (a : s.Spans) (b : t.Spans) :
    Both s t n f f' ↔ equiv a b n f = f' := by
  change _ ↔ (total a t n f).choose = f'
  exact ⟨unique b (total a t n f).choose_spec,fun e => e ▸ (total a t n f).choose_spec⟩

theorem composition (a : s.Spans) (b : t.Spans) (f h : tower X n ⟶ tower X n) :
    equiv a b n (f ≫ h) = equiv a b n f ≫ equiv a b n h :=
  (graph a b).mp ((joint s t n).comp ((graph a b).mpr rfl) ((graph a b).mpr rfl))

end Both
end CatLib.BraidTower
