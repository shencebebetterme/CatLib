/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:08:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedNormalization
public import CatLib.FusionCategory.Frobenius.ConfigurationAction

/-! # Finite sets of integral functions detecting a geometric quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {R Q : Type} [CommRing R] [IsDomain R] [Group Q]
    {Γ : Subgroup (Deck R)} {π : Γ →* Q}

structure Detects {G S : Type} [Group G] [MulAction G S] {Γ : Subgroup G}
    (π : Γ →* Q) (T : Set S) : Prop where
  fin : T.Finite
  stable : ∀ g : Γ, ∀ s ∈ T, g.val • s ∈ T
  detects : ∀ g : Γ, π g = 1 ↔ ∀ s ∈ T, g.val • s = s

theorem exists_finite [Finite Q] (cl : IsClosed (Γ : Set (Deck R)))
    (op : IsOpen (π.ker : Set Γ)) (sur : Surjective π) :
    ∃ T : Set (LiftRing R), Detects π T := by
  let H := π.ker.map Γ.subtype
  have closed : IsClosed (H : Set (Deck R)) :=
    cl.isClosedEmbedding_subtypeVal.isClosedMap _ (π.ker.isClosed_of_isOpen op)
  choose f hf using sur
  have pick (q) : ∃ s : LiftRing R, Jets.Fixed H s ∧ (q ≠ 1 → (f q).val • s ≠ s) := by
    by_cases e : q = 1
    · exact ⟨0,fun _ _ => smul_zero _,fun h => (h e).elim⟩
    have out : (f q).val ∉ H := by
      rintro ⟨g,h,p⟩
      have eq : g = f q := Subtype.ext p
      exact e ((hf q).symm.trans (eq ▸ (show π g = 1 from h)))
    obtain ⟨s,m,t⟩ := Jets.detect closed out
    exact ⟨s,m,fun _ => t⟩
  choose a fix det using pick
  let u (v : Q × Q) := (f v.1).val • a v.2
  have act (g : Γ) (q) : g.val • a q = u (π g,q) := by
    unfold u
    rw [← inv_smul_eq_iff,← mul_smul]
    exact fix q _ ⟨(f (π g))⁻¹*g,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hf,inv_mul_cancel]),rfl⟩
  refine ⟨range u,finite_range _,?_,?_⟩
  · rintro g _ ⟨⟨q,r⟩,rfl⟩
    exact ⟨(π (g * f q),r), (act (g * f q) r).symm.trans (mul_smul _ _ _)⟩
  intro g
  constructor
  · rintro h _ ⟨⟨q,r⟩,rfl⟩
    change g.val • ((f q).val • a r) = _
    rw [← mul_smul,← Subgroup.coe_mul,act,map_mul,h,one_mul,hf]
  intro h
  by_contra ne
  exact det _ ne ((act g _).symm.trans (h _ ⟨(π (1:Γ),_),
    (act 1 _).symm.trans (one_smul _ _)⟩))

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
