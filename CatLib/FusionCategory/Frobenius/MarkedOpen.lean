/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:37:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredCover
public import CatLib.FusionCategory.Frobenius.ColoredConfiguration

/-! # Forgetting labels on the nonzero sum open -/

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

open CatLib.PlaneConfiguration Intermediate Topology

variable (H : Subgroup (Equiv.Perm (Fin n)))

def mass : C(Intermediate H,ℂ) where
  toFun := Quotient.lift (fun z : Ordered n => ∑ i, z.val i) (by
    rintro z _ ⟨s,rfl⟩
    exact (Equiv.sum_comp s.val z.val).symm)
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp continuous_subtype_val).quotient_lift _

theorem mass_mark (z : Ordered n) : mass H (mark H z) = ∑ i, z.val i := rfl

abbrev Colored := {x : Intermediate H // mass H x ≠ 0}

def tuple (z : Space n) : Ordered n := ⟨z.val,z.2.1⟩

theorem tuple_open : IsOpenEmbedding (tuple (n := n)) := by
  have c : Continuous (tuple (n := n)) := continuous_subtype_val.subtype_mk _
  rw [isOpenEmbedding_iff]
  refine ⟨IsEmbedding.of_comp c continuous_subtype_val IsEmbedding.subtypeVal,?_⟩
  have e : range (tuple (n := n)) = (Subtype.val : Ordered n → _) ⁻¹' shape n :=
    Set.ext fun z => ⟨by rintro ⟨x,rfl⟩; exact x.2,fun m => ⟨⟨_,m⟩,rfl⟩⟩
  rw [e]
  exact (isOpen_shape _).preimage continuous_subtype_val

def forget : C(Space n,Colored H) :=
  ⟨fun z => ⟨mark H (tuple z),z.2.2⟩,
    ((continuous_mark H).comp tuple_open.continuous).subtype_mk _⟩

theorem marking : Marking H (forget H) := by
  constructor
  · have t : IsOpenEmbedding (Subtype.val : Colored H → Intermediate H) :=
      (isOpen_ne_fun (mass H).continuous continuous_const).isOpenEmbedding_subtypeVal
    exact IsLocalHomeomorph.of_comp
      ((covering_mark H).isLocalHomeomorph.comp tuple_open.isLocalHomeomorph)
      t.isLocalHomeomorph (forget H).continuous
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := onto H x
    exact ⟨⟨z.val,z.2,hx⟩,rfl⟩
  intro u v
  constructor
  · intro h
    obtain ⟨s,e⟩ := (mark_eq H (x := tuple v) (y := tuple u)).mp (congrArg Subtype.val h.symm)
    exact ⟨s,congrFun (congrArg Subtype.val e)⟩
  rintro ⟨s,h⟩
  exact Subtype.ext ((mark_eq H (x := tuple v) (y := tuple u)).mpr ⟨s,Subtype.ext (funext h)⟩).symm

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
