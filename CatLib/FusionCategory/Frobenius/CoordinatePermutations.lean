/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:34:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittDifferences
public import CatLib.FusionCategory.Frobenius.WittPermutations

/-! # Field automorphisms permuting configurations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Equiv

/-- Automorphisms inducing one of the permitted permutations. -/
def group (k : Type) [Field k] [Algebra k K] (x : Fin n → K) (H : Subgroup (Perm (Fin n))) :
    Subgroup Gal(K/k) where
  carrier := {g | ∃ s : H, ∀ j, g (x j) = x (s.val j)}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨u,a⟩ ⟨v,b⟩
    refine ⟨u*v,fun j => ?_⟩
    exact (congrArg g (b j)).trans (a _)
  inv_mem' := by
    rintro g ⟨u,a⟩
    refine ⟨u⁻¹,fun j => ?_⟩
    apply g.injective
    change g (g.symm _) = g (x (u.val⁻¹ j))
    rw [g.apply_symm_apply,a]
    exact congrArg x (u.val.apply_symm_apply j).symm

variable {H : Subgroup (Perm (Fin n))}

/-- Each permitted permutation extends to an automorphism of the ambient field. -/
def Full (k : Type) [Field k] [Algebra k K] (x : Fin n → K) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ s : H, ∃ g : group k x H, ∀ j, g.val (x j) = x (s.val j)

def edges (s : Perm (Fin n)) : Perm (Edge n) :=
  (Equiv.prodCongr s s).subtypeEquiv (fun _ => s.injective.ne_iff.symm)

def rename (s : Perm (Fin n)) : Perm (Form n) := (edges s).optionCongr.optionCongr

theorem rename_form (v : Fin n → R) (s : Perm (Fin n)) (d) :
    form (v ∘ s) d = form v (rename s d) := by
  rcases d with _|(_|a)
  · rfl
  · exact Equiv.sum_comp s v
  rfl

variable (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)

theorem fixed_coords (g : Gal(K/(fieldOf k (units h hn)))) (i) : g (x i) = x i :=
  fixes ((field_eq h hn).symm ▸
    (show x i ∈ IntermediateField.adjoin k (range x) from
      IntermediateField.subset_adjoin _ _ (mem_range_self _))) g

def ordered (g : Gal(K/(fieldOf k (units h hn)))) (H : Subgroup (Perm (Fin n))) :
    group k x H :=
  ⟨g.restrictScalars k,1,fixed_coords h hn g⟩

theorem restrict_ordered (g : group k x H) (t : ∀ j, g.val (x j) = x j) :
    ∃ u : Gal(K/(fieldOf k (units h hn))), g = ordered h hn u H := by
  refine ⟨{ g.val.toRingEquiv with commutes' := ?_ },?_⟩
  · rintro ⟨z,hz⟩
    change g.val z = z
    rw [field_eq h hn] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem _ m => obtain ⟨i,rfl⟩ := m; exact t i
    | algebraMap c => exact g.val.commutes c
    | add _ _ _ _ u v => rw [map_add,u,v]
    | mul _ _ _ _ u v => rw [map_mul,u,v]
    | inv _ _ u => rw [map_inv₀,u]
  · rfl

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]

abbrev lifted (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k K]
    (x : Fin n → K) (H : Subgroup (Perm (Fin n))) :
    group k x H →* RingAut (W p K) :=
  (Witt.lift p (autos k K)).comp (group k x H).subtype

omit [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] in
theorem perm_coords (g : Gal(K/k)) {s : Perm (Fin n)}
    (t : ∀ j, g (x j) = x (s j)) (i) :
    move p g (coords p x i) = coords p x (s i) := by
  rw [move,coord_action,show autos k K g ∘ x = x ∘ s from funext t]
  rfl

omit [CharP k p] [PerfectRing k p] [PerfectRing K p] in
theorem perm_forms (g : Gal(K/k)) {s : Perm (Fin n)}
    (t : ∀ j, g (x j) = x (s j)) (b) :
    move p g (forms p h hn b).val = (forms p h hn (rename s b)).val := by
  rw [val_forms,val_forms,← rename_form]
  exact (form_map (move p g).toRingHom _ b).trans
    (congrArg (fun v => form v b) (funext (perm_coords g t)))

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
