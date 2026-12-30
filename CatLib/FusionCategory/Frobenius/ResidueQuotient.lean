/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:52:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueSpanning
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Transporting the one-puncture calculation through a quotient

The map from a geometric Galois group to a pro-ℓ tower sends
inertia at each additional puncture into a conjugate of a closed
cyclic subgroup. Finite characters and free generators descend
under this condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Multiplicative
variable {B E J : Type} [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {ℓ : ℕ} {D : Set B} {S : Set E} {r : B →* E} {t : B}

structure ResidueQuotient (ℓ : ℕ) (D : Set B) (S : Set E) (r : B →* E) : Prop where
  cont : Continuous r
  lift : S ⊆ r '' D
  inertia : ∀ H : Subgroup E, H.Normal → IsClosed (H : Set E) → S ⊆ H → ∀ g ∈ D, r g ∈ H
  descent : ∀ (F : Type) [Group F] [Finite F], IsPGroup ℓ F →
    ∀ f : B →* F, IsOpen (f.ker : Set B) → (∀ g ∈ D, f g = 1) →
      ∃ u : E →* F, IsOpen (u.ker : Set E) ∧ u.comp r = f

omit [IsTopologicalGroup E] in
theorem FreeAt.remove {I : Type} {c : I → E} {x : J → E}
    (h : FreeAt ℓ ∅ (Sum.elim c x)) : FreeAt ℓ (range c) x := by
  intro F _ _ p y
  obtain ⟨u,⟨o,_,e⟩,uniq⟩ := h F p (Sum.elim (fun _ => 1) y)
  refine ⟨u,⟨o,?_,fun i => e (.inr i)⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact e (.inl i)
  rintro v ⟨k,d,m⟩
  apply uniq
  exact ⟨k,by simp,Sum.rec (fun i => d _ (mem_range_self i)) m⟩

namespace ResidueQuotient

variable (q : ResidueQuotient ℓ D S r)

include q

theorem free {x : J → E} (h : FreeAt ℓ S x) {y : J → B} (e : ∀ i, r (y i) = x i) :
    FreeAt ℓ D y := by
  intro F _ _ p v
  obtain ⟨f,⟨o,k,m⟩,a⟩ := h F p v
  refine ⟨f.comp r,⟨o.preimage q.cont,q.inertia f.ker inferInstance
    (f.ker.isClosed_of_isOpen o) (fun g hg => k g hg),?_⟩,?_⟩
  · intro i
    rw [MonoidHom.comp_apply,e,m]
  rintro u ⟨c,d,b⟩
  obtain ⟨w,l,rfl⟩ := q.descent F p u c d
  suffices w = f by rw [this]
  refine a w ⟨l,?_,fun i => by rw [← e]; exact b i⟩
  intro g hg
  obtain ⟨z,mz,rfl⟩ := q.lift hg
  exact d z mz

variable [Fact ℓ.Prime]

omit [IsTopologicalGroup E] in
theorem cyclic (h : CyclicRelation ℓ S (r t)) : CyclicRelation ℓ D t := by
  intro n f o k
  have p : IsPGroup ℓ (Multiplicative (ZMod (ℓ^n))) := IsPGroup.of_card (n := n)
    (by rw [Nat.card_congr (toAdd : Multiplicative (ZMod (ℓ^n)) ≃ _),Nat.card_zmod])
  obtain ⟨w,l,rfl⟩ := q.descent _ p f o k
  refine h n w l ?_
  intro g hg
  obtain ⟨z,mz,rfl⟩ := q.lift hg
  exact k z mz

theorem character (d : ModCharacter ℓ D) :
    ∃ a : ModCharacter ℓ S, ∀ g, a.val (r g) = d.val g := by
  have p : IsPGroup ℓ (Multiplicative (ZMod ℓ)) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_congr (toAdd : Multiplicative (ZMod ℓ) ≃ _),Nat.card_zmod,pow_one])
  obtain ⟨w,o,h⟩ := q.descent _ p d.hom d.open_ker
    (fun g m => congrArg ofAdd (d.kill g m))
  have c : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun g => x⁻¹ * g) ⁻¹' w.ker,o.preimage (continuous_const.mul continuous_id),
      by simp,fun y hy => ?_⟩
    have k : w (x⁻¹*y) = 1 := hy
    rw [map_mul,map_inv,inv_mul_eq_one] at k
    exact k.symm
  have e (g : B) : toAdd (w (r g)) = d.val g :=
    congrArg toAdd (DFunLike.congr_fun h g)
  refine ⟨⟨_,c.comp toAdd,fun x y => by simp,?_⟩,e⟩
  intro g hg
  obtain ⟨z,mz,rfl⟩ := q.lift hg
  exact (e z).trans (d.kill z mz)

omit q [IsTopologicalGroup E] in
theorem sheet_kernel (a : ModCharacter ℓ S) (s : ZMod ℓ → E) (e : ∀ i, a.val (s i) = i)
    (χ : a.hom.ker →* Multiplicative (ZMod ℓ))
    (k : ∀ g ∈ S, ∀ i, χ (a.sheet s e g i) = 1) :
    S ⊆ (χ.ker.map a.hom.ker.subtype).normalCore := by
  intro g hg b
  let i := a.val b
  let h : a.hom.ker := ⟨b * (s i)⁻¹,by
    change a.val (b * (s i)⁻¹) = 0
    rw [a.mul,a.inv,e]
    exact add_neg_cancel _⟩
  refine ⟨h * a.sheet s e g i * h⁻¹,?_,?_⟩
  · change χ (h * a.sheet s e g i * h⁻¹) = 1
    rw [map_mul,map_mul,map_inv,k g hg,mul_one,mul_inv_cancel]
  simp only [Subgroup.subtype_apply,Subgroup.coe_mul,Subgroup.coe_inv,h,
    ModCharacter.sheet,a.kill g hg,add_zero]
  group

theorem covers (h : CoverResidues ℓ S (r t)) : CoverResidues ℓ D t := by
  intro d s e
  obtain ⟨a,p⟩ := q.character d
  let u := r ∘ s
  have v (i) : a.val (u i) = i := (p _).trans (e i)
  obtain ⟨χ,o,k,w⟩ := h a u v
  let z : d.hom.ker →* a.hom.ker := (r.comp d.hom.ker.subtype).codRestrict _ fun g => by
    change a.val (r g.val) = 0
    rw [p]
    exact g.property
  have c : Continuous z := (q.cont.comp continuous_subtype_val).subtype_mk _
  have eq (g i) : z (d.sheet s e g i) = a.sheet u v (r g) i := by
    apply Subtype.ext
    change r (s i * g * (s (i + d.val g))⁻¹) =
      u i * r g * (u (i + a.val (r g)))⁻¹
    rw [map_mul,map_mul,map_inv,p]
    rfl
  refine ⟨χ.comp z,o.preimage c,?_,fun i => by rw [MonoidHom.comp_apply,eq,w]⟩
  intro g m i
  let H := χ.ker.map a.hom.ker.subtype
  have op : IsOpen (H : Set E) := a.open_ker.isOpenMap_subtype_val _ o
  have closed := H.normalCore_isClosed (H.isClosed_of_isOpen op)
  have he := q.inertia H.normalCore inferInstance closed (sheet_kernel a u v χ k) g m
  obtain ⟨b,hb,hb'⟩ := he (u i)
  rw [MonoidHom.comp_apply,eq]
  have eg : a.sheet u v (r g) i = b := by
    apply Subtype.ext
    change u i * r g * (u (i + a.val (r g)))⁻¹ = b.val
    rw [p,d.kill _ m,add_zero]
    exact hb'.symm
  rw [eg]
  exact hb

end ResidueQuotient

variable [Fact ℓ.Prime]

/-- The finite data retained at a selected puncture. -/
structure FiniteResidues (ℓ : ℕ) [Fact ℓ.Prime] (D : Set B) (t : B) : Prop where
  free : ∃ (n : ℕ) (x : Fin n → B), FreeAt ℓ D x
  relation : CyclicRelation ℓ D t
  cover : CoverResidues ℓ D t

theorem ResidueQuotient.pull (q : ResidueQuotient ℓ D S r) (surj : Function.Surjective r)
    (h : FiniteResidues ℓ S (r t)) : FiniteResidues ℓ D t := by
  obtain ⟨n,x,k⟩ := h.free
  choose y e using fun i => surj (x i)
  exact ⟨⟨n,y,q.free k e⟩,q.cyclic h.relation,q.covers h.cover⟩

end CatLib.Frobenius.External.Companion
