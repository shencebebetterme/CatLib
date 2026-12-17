/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:01:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrandDescent

/-! # Permuting the colors of the strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding ColoredBraid Disk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {n : ℕ} {w : Fin n → I}

abbrev order (w : Fin n → I) (t : GroupOn n) := w ∘ endpointPerm n t

theorem down {g : GroupOn n} (t : GroupOn n) (h : g ∈ stabilizer w) :
    t⁻¹*g*t ∈ stabilizer (order w t) := by
  change order w t ∘ endpointPerm n (t⁻¹*g*t) = order w t
  funext i
  simp only [order,Function.comp_apply,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  exact congrFun h _

theorem up {g : GroupOn n} (t : GroupOn n) (h : g ∈ stabilizer (order w t)) :
    t*g*t⁻¹ ∈ stabilizer w := by
  change w ∘ endpointPerm n (t*g*t⁻¹) = w
  funext i
  have e := congrFun h ((endpointPerm n t)⁻¹ i)
  simp only [order,Function.comp_apply,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,Equiv.apply_symm_apply] at e ⊢
  exact e

def reorder (w : Fin n → I) (t : GroupOn n) : stabilizer (order w t) →* stabilizer w :=
  ((MulAut.conj t).toMonoidHom.comp (stabilizer _).subtype).codRestrict _
    fun g => up t g.property

def undo (w : Fin n → I) (t : GroupOn n) : stabilizer w →* stabilizer (order w t) :=
  ((MulAut.conj t⁻¹).toMonoidHom.comp (stabilizer _).subtype).codRestrict _
    fun g => by
      change t⁻¹*g.val*t⁻¹⁻¹ ∈ _
      rw [inv_inv]
      exact down t g.property

theorem undo_injective (w : Fin n → I) (t : GroupOn n) : Function.Injective (undo w t) :=
  fun _ _ e => Subtype.ext ((MulAut.conj t⁻¹).injective (congrArg Subtype.val e))

def reorderSplit (w : Fin n → I) (t : GroupOn n) : StrandDescent.Split w (order w t) where
  p := undo w t
  s := reorder w t
  section_eq g := by
    apply Subtype.ext
    change t⁻¹*(t*g.val*t⁻¹)*t⁻¹⁻¹ = g.val
    group
  send_disk g hg := ⟨undo w t g,hg.conjugate t⁻¹,1,(pow_one _).symm⟩

abbrev permuted (ρ : Representation ℂ (stabilizer w) V) (t : GroupOn n) :
    Representation ℂ (stabilizer (order w t)) V := ρ.comp (reorder w t)

theorem reordered_disk (t : GroupOn n) (g : stabilizer (order w t)) (hg : DiskTwist g.val) :
    DiskTwist (reorder w t g).val := hg.conjugate t

end CatLib.Frobenius.External.Forget
