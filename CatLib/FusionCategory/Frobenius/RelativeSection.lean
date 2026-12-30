/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:59:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeSubgroups

/-! # Stable sections from decomposition groups

A closed subgroup mapping onto the arithmetic base supplies a
section after its inertia is killed. Over a field with trivial
geometric group the geometric section is automatic.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A U : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group U] [TopologicalSpace U] [T2Space U]

namespace RelativeGroup

variable (P : RelativeGroup A U) (D : Subgroup U)


abbrev Sequence := FiberSequence (P.B D).subtype D.subtype (P.i D) (P.q D) P.projection

def Splits : Prop := ∀ g : A, ∃ a : A, P.p a = P.p g ∧ ∃ S : P.Sequence D, S.Stable (P.π a)

variable [T2Space A] [CompactSpace A] [IsTopologicalGroup U] [D.Normal]

def sequence (f : D →* P.Total) (c : Continuous f) (e : ∀ x, P.projection (f x) = x.val) :
    P.Sequence D where
  total := ⟨continuous_subtype_val,Subtype.val_injective,by rw [Subgroup.range_subtype]; infer_instance⟩
  base := ⟨continuous_subtype_val,Subtype.val_injective,by rw [Subgroup.range_subtype]; infer_instance⟩
  fiber := ⟨continuous_subtype_val,Subtype.val_injective,by
    change P.M.subtype.range.Normal
    rw [Subgroup.range_subtype]
    infer_instance⟩
  geom := {
    continuous := continuous_subtype_val.subtype_mk _
    injective := fun _ _ h => Subtype.ext (congrArg (fun x : P.B D => x.val) h)
    normal := by
      have eq : (P.i D).range = (P.q D).ker := by
        ext x
        exact ⟨by rintro ⟨a,rfl⟩; exact Subtype.ext a.property,fun h =>
          ⟨⟨x.val,congrArg Subtype.val (show P.q D x = 1 from h)⟩,rfl⟩⟩
      rw [eq]
      infer_instance
    quotient := (P.projection_continuous.comp continuous_subtype_val).subtype_mk _
    lift := f.codRestrict _ (fun x => show P.projection (f x) ∈ D by rw [e]; exact x.property)
    lift_continuous := c.subtype_mk _
    right := fun x => Subtype.ext (e x)
    exact := by
      intro x
      constructor
      · intro h
        exact ⟨⟨x.val,congrArg Subtype.val h⟩,rfl⟩
      rintro ⟨m,rfl⟩
      exact Subtype.ext m.property }
  commute := fun _ => rfl
  cont := P.projection_continuous
  onto := P.projection_surjective
  kernel := fun a h => ⟨⟨a,h⟩,rfl⟩

theorem splits_of_trivial [Subsingleton D] : P.Splits D := by
  intro g
  have e (x : D) : P.projection ((1 : D →* P.Total) x) = x.val := by
    rw [Subsingleton.elim x 1,map_one,map_one]
    rfl
  let S := P.sequence D 1 continuous_const e
  refine ⟨g,rfl,S,fun x => ?_⟩
  rw [Subsingleton.elim x 1,map_one,map_one,map_one]

theorem splits_of_section (f : U →* P.Total) (c : Continuous f)
    (e : ∀ x, P.projection (f x) = x) : P.Splits D := by
  intro g
  let S := P.sequence D (f.comp D.subtype) (c.comp continuous_subtype_val) (fun x => e _)
  obtain ⟨a,h⟩ := P.surjective (f (P.p g))
  have d : P.projection (P.π a) = P.p g := (congrArg P.projection h).trans (e _)
  refine ⟨a,d,S,fun x => ?_⟩
  apply S.total.injective
  rw [S.total.conjugate]
  change f (D.subtype (S.base.action _ _)) = _ * f (D.subtype x) * _
  rw [S.base.conjugate,d,h,map_mul,map_mul,map_inv,map_inv,map_inv]

theorem splits_of_decomposition (H : Subgroup A) [CompactSpace H]
    (h : ∀ u, ∃ a ∈ H, P.p a = u) (k : ∀ a ∈ H, P.p a = 1 → a ∈ P.J) : P.Splits D := by
  let t := P.p.comp H.subtype
  let v := P.π.comp H.subtype
  have s : Function.Surjective t := fun u => by
    obtain ⟨a,m,d⟩ := h u
    exact ⟨⟨a,m⟩,d⟩
  have l : t.ker ≤ v.ker := fun a w => P.kills (k _ a.property w)
  let f := t.liftOfSurjective s ⟨v,l⟩
  have e (x) : f (t x) = v x := MonoidHom.liftOfRightInverse_comp_apply t _
    (Function.rightInverse_surjInv s) ⟨v,l⟩ x
  have ct : Continuous t := P.cont.comp continuous_subtype_val
  refine P.splits_of_section D f
    ((ct.isClosedMap.isQuotientMap ct s).continuous_iff.mpr ?_) ?_
  · rw [show f ∘ t = v from funext e]
    exact P.continuous.comp continuous_subtype_val
  intro x
  obtain ⟨y,rfl⟩ := s x
  rw [e]
  rfl

end RelativeGroup

end CatLib.Frobenius.External.Companion
