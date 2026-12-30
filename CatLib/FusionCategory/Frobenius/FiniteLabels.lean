/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:46:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedFrobenius

/-! # Finite labels on the arithmetic group

A finite permutation action survives the prime-to-p quotient away
from the primes dividing its order. When the meridians fix the
labels and Frobenius preserves their action, the labeling extends
to the arithmetic group over every extension of the ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {P F G : Type} [Group P] [Group F] [Group G] [TopologicalSpace P]
  {φ : P ≃ₜ* P} {p r e : ℕ} {S : Set G} {f : G →* F}

/-- The action preserves the labels on the completion. The closed
preimage condition gives the finite target its discrete topology. -/
def PreservesLabels (f : G →* F) (p : ℕ)
    (φ : primeCompletion G p ≃ₜ* primeCompletion G p) : Prop :=
  ∀ β : primeCompletion G p →* F, (∀ W : Set F, IsClosed (β ⁻¹' W)) →
    (∀ g, β (mark G p g) = f g) → ∀ x, β (φ x) = β x

namespace ArithmeticAction

theorem fixed (A : ArithmeticAction φ) [TopologicalSpace F] [T2Space F]
    (u : P →* F) (c : Continuous u) (h : ∀ x, u (φ x) = u x) (z : ProInt) :
    ∀ x, u (A.act z x) = u x := by
  apply proInt_induction (C := fun w => ∀ x, u (A.act w x) = u x)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (c.comp (A.cont.comp (continuous_id.prodMk (continuous_const (y := x)))))
      continuous_const
  · intro y
    rw [map_one]
    rfl
  · intro a b ha hb y
    rw [map_mul,MulAut.mul_apply,ha,hb]
  · intro a ha y
    rw [← ha (A.act a⁻¹ y),← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  · intro x
    rw [A.gen]
    exact h x

/-- Extend the permutation map trivially on the arithmetic section. -/
def labels (A : ArithmeticAction φ) [TopologicalSpace F] [T2Space F]
    (u : P →* F) (c : Continuous u) (h : ∀ x, u (φ x) = u x) : A.Total →* F where
  toFun x := u (A.left x)
  map_one' := map_one u
  map_mul' x y := by rw [A.mul_left,map_mul,A.fixed u c h]

end ArithmeticAction

namespace MarkedFrobenius

variable {M : MarkedFrobenius S r p} {U : M.QuotientAction e}

/-- A finite quotient on the arithmetic group extending the prescribed
labels and trivial on the section. -/
structure Labels (U : M.QuotientAction e) (f : G →* F) where
  action : U.Total →* F
  openKernel : IsOpen (action.ker : Set U.Total)
  braid : ∀ g, action (U.embed (markPower S r p g)) = f g
  section_eq : ∀ z, action (U.sectionMap z) = 1

theorem labels [Finite F] (M : MarkedFrobenius S r p) (U : M.QuotientAction e)
    (hp : p.Prime) (order : ¬ p ∣ Nat.card F) (kill : ∀ g ∈ S, f g = 1)
    (fixed : PreservesLabels f p M.openAction) : Nonempty (Labels U f) := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  have away : Away p F := fun _ h =>
    Primary.trivial hp (MonoidHom.id F) (isOpen_discrete _) order h
  obtain ⟨u,c,h⟩ := away.extend_powers (S := S) (r := r) f
    (fun g hg => by rw [map_pow,kill g hg,one_pow])
  have k (x) : u (M.quotientAction x) = u x := by
    obtain ⟨y,rfl⟩ := M.onto x
    rw [← M.commutes]
    apply fixed (u.comp M.projection)
      (fun W => (isClosed_discrete W).preimage (c.comp M.continuous))
    intro g
    rw [MonoidHom.comp_apply,M.marking,h]
  have power (n : ℕ) (x) : u (frobeniusPower M.quotientAction n x) = u x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      change u (frobeniusPower M.quotientAction n (M.quotientAction x)) = u x
      rw [ih,k]
  refine ⟨⟨U.labels u c (power e),?_,h,fun _ => map_one u⟩⟩
  exact (isOpen_discrete ({1} : Set F)).preimage (c.comp U.continuous_left)

namespace Labels

variable (R : Labels U f)

def ordered : ProfiniteGrp.{0} := by
  have k : IsClosed (R.action.ker : Set U.Total) :=
    (show OpenSubgroup U.Total from ⟨R.action.ker,R.openKernel⟩).isClosed
  have : CompactSpace R.action.ker := isCompact_iff_compactSpace.mp k.isCompact
  exact ProfiniteGrp.of R.action.ker

def includeOrdered : R.ordered →* U.Total := R.action.ker.subtype

theorem continuous : Continuous R.includeOrdered := continuous_subtype_val

theorem isOpenMap : IsOpenMap R.includeOrdered := R.openKernel.isOpenMap_subtype_val

theorem contains (g : G) :
    U.embed (markPower S r p g) ∈ R.includeOrdered.range ↔ f g = 1 := by
  change U.embed (markPower S r p g) ∈ R.action.ker.subtype.range ↔ _
  rw [Subgroup.range_subtype,MonoidHom.mem_ker,R.braid]

/-- Ordered loops and the arithmetic section lie on the cover. -/
def point (x : f.ker × ProInt) : R.ordered :=
  (⟨U.embed (markPower S r p x.1.val) * U.sectionMap x.2,by
    rw [MonoidHom.mem_ker,map_mul,R.braid,R.section_eq,mul_one]
    exact x.1.property⟩ : R.action.ker)

/-- These elements are dense in the entire cover. -/
theorem dense : DenseRange R.point := by
  let a : G × ProInt → U.Total :=
    fun x => U.coords.symm (markPower S r p x.1,x.2)
  have d : DenseRange a :=
    U.coords.symm.surjective.denseRange.comp
      ((markPower_dense S r p).prodMap denseRange_id) U.coords.symm.continuous
  have dc : Dense (range a) := d
  apply (dc.preimage R.isOpenMap).mono
  rintro x ⟨⟨g,z⟩,eq⟩
  have e : U.embed (markPower S r p g) * U.sectionMap z = R.includeOrdered x :=
    (SemidirectProduct.mk_eq_inl_mul_inr z (markPower S r p g)).symm.trans eq
  have hx : R.action (R.includeOrdered x) = 1 := (show R.action.ker from x).property
  rw [← e,map_mul,R.braid,R.section_eq,mul_one] at hx
  exact ⟨(⟨g,hx⟩,z),Subtype.ext e⟩

end Labels
end MarkedFrobenius
end CatLib.Frobenius.External.Companion
