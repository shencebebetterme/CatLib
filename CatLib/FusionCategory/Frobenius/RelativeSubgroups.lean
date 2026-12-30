/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeGroup

/-! # The arithmetic and geometric maps to the relative quotient -/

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

def B : Subgroup P.Total := D.comap P.projection
instance [D.Normal] : (P.B D).Normal := Subgroup.normal_comap _

def M : Subgroup P.Total := P.projection.ker
instance : P.M.Normal := MonoidHom.normal_ker _

def i : P.M →* P.B D := P.M.subtype.codRestrict _ (fun g =>
  show P.projection g.val ∈ D by rw [show P.projection g.val = 1 from g.property]; exact D.one_mem)

def q : P.B D →* D := (P.projection.comp (P.B D).subtype).codRestrict _ (fun x => x.property)

def fiberMap : P.p.ker →* P.M :=
  (P.π.comp P.p.ker.subtype).codRestrict _ (fun x => x.property)

theorem fiber_cont : Continuous P.fiberMap :=
  (P.continuous.comp continuous_subtype_val).subtype_mk _

theorem fiber_surj : Function.Surjective P.fiberMap := by
  rintro ⟨b,hb⟩
  obtain ⟨x,rfl⟩ := P.surjective b
  exact ⟨⟨x,hb⟩,rfl⟩

theorem factor_fiber [T2Space A] [CompactSpace P.p.ker] (t : ℕ) :
    TameKernel t P.fiberMap {x | x.val ∈ P.J} := by
  refine TameKernel.of_generators (fun _ m => Subtype.ext (P.kills m)) ?_
  intro x m
  exact P.generates _ le_rfl x (congrArg Subtype.val (show P.fiberMap x = 1 from m))

variable {D} {H : Subgroup A} (e : ∀ x, P.p x ∈ D ↔ x ∈ H)

def s (e : ∀ x, P.p x ∈ D ↔ x ∈ H) : H →* P.B D :=
  (P.π.comp H.subtype).codRestrict _ (fun x => (e _).mpr x.property)

theorem onto_s : Function.Surjective (P.s e) := by
  rintro ⟨b,hb⟩
  obtain ⟨x,rfl⟩ := P.surjective b
  exact ⟨⟨x,(e x).mp hb⟩,rfl⟩

theorem square [D.Normal] [H.Normal] :
    FrobeniusMap H.subtype (P.B D).subtype (P.s e) P.π :=
  ⟨⟨continuous_subtype_val,Subtype.val_injective,by rw [Subgroup.range_subtype]; infer_instance⟩,
    ⟨continuous_subtype_val,Subtype.val_injective,by rw [Subgroup.range_subtype]; infer_instance⟩,
    (P.continuous.comp continuous_subtype_val).subtype_mk _,P.continuous,P.onto_s e,fun _ => rfl⟩

theorem factor_geom [T2Space A] [CompactSpace H] (t : ℕ) :
    TameKernel t (P.s e) {x | x.val ∈ P.J} := by
  refine TameKernel.of_generators (fun _ m => Subtype.ext (P.kills m)) ?_
  intro x m
  apply P.generates H _ x (congrArg Subtype.val (show P.s e x = 1 from m))
  intro a ha
  exact (e a).mp ((show P.p a = 1 from ha).symm ▸ D.one_mem)

variable [T2Space A] [CompactSpace A] [IsTopologicalGroup U]

instance compactB [CompactSpace D] : CompactSpace (P.B D) := by
  have closed : IsClosed (D : Set U) := isCompact_iff_compactSpace.mpr inferInstance |>.isClosed
  exact isCompact_iff_compactSpace.mp (closed.preimage P.projection_continuous).isCompact

instance compactM : CompactSpace P.M :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq P.projection_continuous continuous_const).isCompact

end RelativeGroup

end CatLib.Frobenius.External.Companion
