/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:42:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalRelations

/-! # Homogeneous coordinates on a configuration chart -/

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

variable {b : Fin (n+1) → Form n}

structure Spanning (b : Fin (n+1) → Form n) : Prop where
  one : none ∈ range b
  mass : some none ∈ range b
  connected : ∀ {A : Type} (v : Fin n → A),
    (∀ a : Edge n, some (some a) ∈ range b → v a.val.1 = v a.val.2) → ∀ i j, v i = v j

theorem spanning {i} (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (f : Flag k (values (units h hn)) i n) : Spanning f.pivot := by
  have z (d : Form n) : form x d ∈ span k (form x '' range f.pivot) := by
    apply span_mono _ (f.span d)
    rintro _ ⟨t,_,rfl⟩
    exact ⟨_,mem_range_self _,rfl⟩
  refine ⟨contains_one h (z _),contains_sum h hn (z _),?_⟩
  intro A v same a c
  by_cases e : a = c
  · rw [e]
  let d : Edge n := ⟨(a,c),e⟩
  have eq := constant_on h hn d (z _) (fun t => if v a = v t then 1 else 0)
    (fun t ht => by rw [same t ht])
  simpa [d] using eq

def homogeneous (v : Option (Fin n) → R) : Form n → R
  | none => v none
  | some none => ∑ i, v (some i)
  | some (some a) => v (some a.val.1) - v (some a.val.2)

theorem homogeneous_longer (v : Fin n → R) (d) :
    homogeneous (longer v) d = form v d := by rcases d with _|(_|a) <;> rfl

def chartMap (k : Type) [Field k] (b : Fin (n+1) → Form n) :
    (Option (Fin n) → k) →ₗ[k] (Fin (n+1) → k) where
  toFun v t := homogeneous v (b t)
  map_add' v w := by
    funext t
    simp only [Pi.add_apply]
    rcases b t with _|(_|a) <;> simp [homogeneous,Finset.sum_add_distrib]
    ring
  map_smul' a v := by
    funext t
    simp only [Pi.smul_apply,RingHom.id_apply]
    rcases b t with _|(_|z) <;> simp [homogeneous,Finset.mul_sum,mul_sub]

theorem Spanning.bijective (s : Spanning b) (hn : (n:k) ≠ 0) : Bijective (chartMap k b) := by
  suffices h : Injective (chartMap k b) from ⟨h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp) (f := chartMap k b)).mp h⟩
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro v hv
  have z (a) (m : a ∈ range b) : homogeneous v a = 0 := by
    obtain ⟨t,rfl⟩ := m
    exact congrFun (show chartMap k b v = 0 from hv) t
  have e := s.connected (v ∘ some) fun a m => sub_eq_zero.mp (z _ m)
  funext a
  cases a with
  | none => exact z _ s.one
  | some i =>
    have t := z _ s.mass
    have eq (j) : v (some j) = v (some i) := e j i
    change (∑ j, v (some j)) = 0 at t
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    exact (mul_eq_zero.mp t).resolve_left hn

def normalized (v : Option (Fin n) → k) : Fin n → k := fun i => v (some i) / v none

theorem normalized_form (v : Option (Fin n) → k) (ne : v none ≠ 0) (d : Form n) :
    form (normalized v) d = homogeneous v d / v none := by
  rcases d with _|(_|a)
  · exact (div_self ne).symm
  · simp [form,normalized,homogeneous,div_eq_mul_inv,Finset.sum_mul]
  exact (sub_div _ _ _).symm

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
